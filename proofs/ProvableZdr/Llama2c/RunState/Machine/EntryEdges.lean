import ProvableZdr.Llama2c.RunState.Machine.CallocReach

namespace ProvableZdr.Llama2c.RunState.Machine.EntryEdges
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs.VM
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

open Img Mallocng.ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

/-- No allocator instruction branches or returns by a statically named
    continuation to the beginning of the outer calloc. -/
def jump (f : Sym) : Target → Bool
  | .local b => f != "calloc" || b != 0
  | .fn g => g != "calloc"
  | _ => false

def call (f : Sym) : Target → Bool
  | .sys | .trap => true
  | t => jump f t

def checked (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ tail => checked f tail
  | _, .terminate (.br e) => jump f e.target
  | _, .terminate (.condBr _ yes no) => jump f yes.target && jump f no.target
  | _, .terminate (.switchBr _ es) => es.all fun e => jump f e.2.target
  | _, .terminate (.switchCall _ es k) => es.all (fun e => call f e.2.target) && jump f k.target
  | _, .terminate (.call e k) => call f e.target && jump f k.target
  | _, .terminate (.ret ..) => true

private def mallocJump (f : Sym) : Target → Bool
  | .local b => decide (b < MallocReach.blockCount f)
  | .fn g => decide (0 < MallocReach.blockCount g)
  | _ => false

private def mallocCall (f : Sym) : Target → Bool
  | .sys | .trap => true
  | t => mallocJump f t

private theorem sharedJump {f t} (member : MallocReach.certificate.Member f)
    (ok : mallocJump f t = true) : jump f t = true := by
  have excluded : ¬ MallocReach.certificate.Member "calloc" := by decide
  cases t with
  | «local» b =>
    have different : f ≠ "calloc" := fun eq => excluded (eq ▸ member)
    simp [jump,different]
  | fn g =>
    have member' : MallocReach.certificate.Member g := of_decide_eq_true ok
    have different : g ≠ "calloc" := fun eq => excluded (eq ▸ member')
    simp [jump,different]
  | dyn | sys | trap | sigreturn => contradiction

private theorem sharedCall {f t} (member : MallocReach.certificate.Member f)
    (ok : mallocCall f t = true) : call f t = true := by
  cases t with
  | «local» b => exact sharedJump (t:=.local b) member ok
  | fn g => exact sharedJump (t:=.fn g) member ok
  | sys | trap => rfl
  | dyn | sigreturn => contradiction

private theorem shared {f n} (member : MallocReach.certificate.Member f) (body : Body KernelData n)
    (safe : ClosureCertificate.targets MallocReach.blockCount f body = true) : checked f body = true := by
  induction body with
  | letOp _ _ _ ih => exact ih safe
  | terminate term =>
    cases term with
    | br e => exact sharedJump member safe
    | condBr _ yes no =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp safe
      exact Bool.and_eq_true_iff.mpr ⟨sharedJump member a,sharedJump member b⟩
    | switchBr _ es =>
      exact List.all_eq_true.mpr fun e he => sharedJump member (List.all_eq_true.mp safe _ he)
    | switchCall _ es cont =>
      obtain ⟨arms,k⟩ := Bool.and_eq_true_iff.mp safe
      exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun e he =>
        sharedCall member (List.all_eq_true.mp arms _ he),sharedJump member k⟩
    | call e k =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp safe
      exact Bool.and_eq_true_iff.mpr ⟨sharedCall member a,sharedJump member b⟩
    | ret => rfl

private theorem ofTable {e : X86Proofs.VM.Entry KernelData} {f n}
    (past : ∀ b, n ≤ b → e.func.blocks b = none)
    (table : ∀ b : Fin n, (e.func.blocks b.val).all (checked f) = true) {b body}
    (atBlock : e.func.blocks b = some body) : checked f body = true := by
  have low : b < n := by
    apply Nat.lt_of_not_ge
    intro beyond
    rw [past b beyond] at atBlock
    contradiction
  simpa only [atBlock,Option.all_some] using table ⟨b,low⟩

/-- This covers every linked edge, including the 325 blocks shared with malloc. -/
theorem block {f e b body} (member : CallocReach.certificate.Member f)
    (found : image.entry f = some e) (atBlock : e.func.blocks b = some body) : checked f body = true := by
  rcases CallocReach.members member with malloc | extra
  · exact shared malloc _ (MallocReach.certificate.blocks malloc found _ _ atBlock)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
  rcases extra with rfl | rfl | rfl
  · have linked : image.entry "calloc" = some ⟨Fn.calloc.fn,place_calloc⟩ :=
      Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.calloc.fn,place_calloc⟩)
        (i:=entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "calloc")) rfl
    cases Option.some.inj (linked.symm.trans found)
    exact ofTable (e:=⟨Fn.calloc.fn,place_calloc⟩) (f:="calloc") (n:=23) (Fn.calloc.blocks_past _) (by decide +kernel) atBlock
  · have linked : image.entry "__malloc_allzerop" = some ⟨Fn.__malloc_allzerop.fn,place___malloc_allzerop⟩ :=
      Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__malloc_allzerop.fn,place___malloc_allzerop⟩)
        (i:=entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "__malloc_allzerop")) rfl
    cases Option.some.inj (linked.symm.trans found)
    exact ofTable (e:=⟨Fn.__malloc_allzerop.fn,place___malloc_allzerop⟩) (f:="__malloc_allzerop") (n:=34) (Fn.__malloc_allzerop.blocks_past _) (by decide +kernel) atBlock
  · have linked : image.entry "memset" = some ⟨Fn.memset.fn,place_memset⟩ :=
      Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.memset.fn,place_memset⟩)
        (i:=entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "memset")) rfl
    cases Option.some.inj (linked.symm.trans found)
    exact ofTable (e:=⟨Fn.memset.fn,place_memset⟩) (f:="memset") (n:=14) (Fn.memset.blocks_past _) (by decide +kernel) atBlock

private theorem afterOps {f n m} (ops : Ops (OpOn KernelData) n m) {body : Body KernelData m}
    (ok : checked f (ops.append body) = true) : checked f body = true := by
  induction ops with
  | nil => exact ok
  | letOp _ _ _ ih => exact ih ok

private theorem suffix {f n} (is : InstrsOn KernelData Target Target.sig n)
    (ok : checked f is.block = true) (i : Nat) : checked f (is.drop i).2.block = true := by
  induction is generalizing i with
  | last => cases i <;> exact ok
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact ok
    | succ i => exact ih (afterOps _ ok) i

theorem cursor {t root s} (hat : ThreadAt instrs root t s) (member : CallocReach.certificate.Member t.fn) :
    checked t.fn t.cursor.body = true := by
  obtain ⟨e,found,⟨whole,atBlock⟩,is,_,pos,bodyEq,_⟩ := hat
  have ok := block member found atBlock
  rw [←((instrs.fn _ _ found).block _ _ atBlock).block] at ok
  have tail := suffix _ ok t.index
  rw [pos] at tail
  exact bodyEq.symm ▸ tail

end ProvableZdr.Llama2c.RunState.Machine.EntryEdges
