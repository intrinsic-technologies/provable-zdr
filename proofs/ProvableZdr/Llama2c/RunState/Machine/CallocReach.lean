import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach

namespace ProvableZdr.Llama2c.RunState.Machine.CallocReach
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser Img Llama2c.Main.BuildTokenizerSampler
open Mallocng.ScratchDepth.Interior

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def extraCount : Sym → Nat
  | "calloc" => 23
  | "__malloc_allzerop" => 34
  | "memset" => 14
  | _ => 0

def count (f : Sym) := max (MallocReach.blockCount f) (extraCount f)

def pcOK (f : Sym) (pc : BitVec 64) : Bool :=
  if f="calloc" then pc==0x406040 || MallocReach.ordinaryPC pc
  else MallocReach.pcOK f pc

private def jumpOK (c : Sym → Nat) (f : Sym) : Target → Bool
  | .local b => decide (b<c f)
  | .fn g => decide (0<c g)
  | _ => false

private def callOK (c : Sym → Nat) (f : Sym) : Target → Bool
  | .sys | .trap => true
  | t => jumpOK c f t

private theorem jumpMono {a b : Sym → Nat} (le : ∀ f, a f≤b f) {f t}
    (h : jumpOK a f t=true) : jumpOK b f t=true := by
  cases t with
  | «local» i => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) (le f))
  | fn g => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) (le g))
  | dyn | sys | trap | sigreturn => contradiction

private theorem callMono {a b : Sym → Nat} (le : ∀ f, a f≤b f) {f t}
    (h : callOK a f t=true) : callOK b f t=true := by
  cases t with
  | «local» i => exact jumpMono (t := .local i) (f := f) le h
  | fn g => exact jumpMono (t := .fn g) (f := f) le h
  | sys | trap => rfl
  | dyn | sigreturn => contradiction

/-- Checking additional symbols leaves the targets of malloc's original blocks valid. -/
private theorem targetsMono {a b : Sym → Nat} (le : ∀ f,a f≤b f) {f n} (body : Body KernelData n)
    (h : ClosureCertificate.targets a f body=true) : ClosureCertificate.targets b f body=true := by
  induction body with
  | letOp _ _ _ ih => exact ih h
  | terminate terminal =>
    cases terminal with
    | br e => exact jumpMono le h
    | condBr test l r =>
      exact Bool.and_eq_true_iff.mpr ⟨jumpMono le (Bool.and_eq_true_iff.mp h).1,jumpMono le (Bool.and_eq_true_iff.mp h).2⟩
    | switchBr index options =>
      exact List.all_eq_true.mpr fun e he => jumpMono le (List.all_eq_true.mp h e he)
    | switchCall index options k =>
      obtain ⟨calls,after_⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun e he => callMono le (List.all_eq_true.mp calls e he)),jumpMono le after_⟩
    | call e k =>
      exact Bool.and_eq_true_iff.mpr ⟨callMono le (Bool.and_eq_true_iff.mp h).1,jumpMono le (Bool.and_eq_true_iff.mp h).2⟩
    | ret => rfl

private structure Checked (f : Sym) (e : X86Proofs.VM.Entry KernelData) : Prop where
  block : ∀ n body, e.func.blocks n=some body → ClosureCertificate.targets count f body=true
  pc : ∀ i, pcOK f (e.place.pc e.fn.code i)=true

private theorem checked (f : Sym) (e : X86Proofs.VM.Entry KernelData) (n : Nat)
    (past : ∀ b, n≤b → e.func.blocks b=none)
    (edges : ∀ b : Fin n, (e.func.blocks b.val).all (ClosureCertificate.targets count f)=true)
    (addresses : (0::Linux.Decode.tableVals e.fn.code.offsets).all
      (fun off => pcOK f (e.place.base+BitVec.ofNat 64 off))=true) : Checked f e := by
  constructor
  · intro b body found
    have low : b < n := by
      apply Nat.lt_of_not_ge
      intro beyond
      rw [past b beyond] at found
      contradiction
    have atIndex := edges ⟨b,low⟩
    change (e.func.blocks b).all (ClosureCertificate.targets count f) = true at atIndex
    simpa only [found,Option.all_some] using atIndex
  · intro i
    exact List.all_eq_true.mp addresses _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets i))

private theorem inCalloc : Checked "calloc" ⟨Fn.calloc.fn,place_calloc⟩ :=
  checked _ _ 23 (Fn.calloc.blocks_past _) (by decide +kernel) (by decide +kernel)
private theorem inZero : Checked "__malloc_allzerop" ⟨Fn.__malloc_allzerop.fn,place___malloc_allzerop⟩ :=
  checked _ _ 34 (Fn.__malloc_allzerop.blocks_past _) (by decide +kernel) (by decide +kernel)
private theorem inMemset : Checked "memset" ⟨Fn.memset.fn,place_memset⟩ :=
  checked _ _ 14 (Fn.memset.blocks_past _) (by decide +kernel) (by decide +kernel)

theorem members {f : Sym} (member : 0<count f) :
    MallocReach.certificate.Member f ∨ f∈["calloc","__malloc_allzerop","memset"] := by
  by_cases heap : 0<MallocReach.blockCount f
  · exact Or.inl heap
  right
  unfold count extraCount at member
  split at member <;> simp_all

private theorem newSymbol {f e} (which : f∈["calloc","__malloc_allzerop","memset"])
    (lookup : image.entry f=some e) : Checked f e := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl|rfl|rfl
  · cases Option.some.inj ((Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.calloc.fn,place_calloc⟩)
        (i := entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "calloc")) rfl).symm.trans lookup)
    exact inCalloc
  · cases Option.some.inj ((Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__malloc_allzerop.fn,place___malloc_allzerop⟩)
        (i := entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "__malloc_allzerop")) rfl).symm.trans lookup)
    exact inZero
  · cases Option.some.inj ((Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.memset.fn,place_memset⟩)
        (i := entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "memset")) rfl).symm.trans lookup)
    exact inMemset

def certificate : ClosureCertificate where
  count := count
  userPC f pc := pcOK f pc=true
  blocks mem found n body at_ := by
    rcases members mem with heap | extra
    · exact targetsMono (fun g => Nat.le_max_left (MallocReach.blockCount g) (extraCount g)) body
        (MallocReach.certificate.blocks heap found n body at_)
    · exact (newSymbol extra found).block n body at_
  addresses mem found i := by
    rename_i f e
    rcases members mem with heap | extra
    · have notWrapper : f ≠ "calloc" := by rintro rfl;exact (by decide : ¬MallocReach.certificate.Member "calloc") heap
      have addr : MallocReach.pcOK f (e.place.pc e.fn.code i) = true :=
        MallocReach.certificate.addresses heap found i
      simpa only [pcOK,ite_eq_right notWrapper] using addr
    · exact (newSymbol extra found).pc i

end ProvableZdr.Llama2c.RunState.Machine.CallocReach
