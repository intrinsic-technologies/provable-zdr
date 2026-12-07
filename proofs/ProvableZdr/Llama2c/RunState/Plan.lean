import ProvableZdr.Llama2c.RunState.Calloc
import ProvableZdr.Llama2c.RunState.Failure
import ProvableZdr.Llama2c.RunState.Decision
import ProvableZdr.Llama2c.RunState.Installed

namespace ProvableZdr.Llama2c.RunState
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio

abbrev Replies := List (KernelState × Decision)

/-- One actual calloc result and all kernel replies preceding its return. -/
structure Grant where
  field : Field
  ptr : BitVec 64
  replies : Replies

abbrev Grants := List Grant

def observations (g : Grants) : Replies := g.flatMap Grant.replies

def allocated (old : List Range) (g : Grants) := g.foldl
  (fun live e => if e.ptr=0 then live else (e.ptr,e.field.bytes)::live) old

def pointers (g : Grants) : Pointers := fun f => (g.find? (fun e => e.field==f)).map Grant.ptr |>.getD 0

def SafeLog (rs : Replies) := ∀ r∈rs, replyRule r

private theorem recordWith {g : Grants} {p : Pointers} {old : List Range}
    (agrees : ∀ e∈g, p e.field=e.ptr) : allocated old g = record p (g.map Grant.field) old := by
  unfold allocated record
  rw [List.foldl_map]
  induction g generalizing old with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [agrees a List.mem_cons_self]
    exact ih (fun e he => agrees e (List.mem_cons_of_mem _ he))

theorem recordGrants {g : Grants} {old : List Range}
    (unique : (g.map Grant.field).Nodup) :
    allocated old g = record (pointers g) (g.map Grant.field) old := by
  have agrees : ∀ e ∈ g, pointers g e.field=e.ptr := by
    intro e he
    let test := fun a : Grant => a.field==e.field
    have found : g.find? test=some e := by
      induction g with
      | nil => contradiction
      | cons a xs ih =>
        obtain ⟨absent,uniq⟩ := List.nodup_cons.mp unique
        rcases List.mem_cons.mp he with eq|mem
        · subst a; simp [test]
        · have ne : a.field≠e.field := by intro eq; exact absent (eq ▸ List.mem_map.mpr ⟨e,mem,rfl⟩)
          simp only [List.find?_cons,test,beq_eq_false_iff_ne.mpr ne]
          exact ih uniq mem
    change ((g.find? test).map Grant.ptr).getD 0=e.ptr
    rw [found]; rfl
  exact recordWith agrees

structure Plan where
  outer : Call
  env : HeapEnv
  initial : HeapState
  tid : Tid
  session : Session
  holds : Nat → Regs → KernelData → HeapState → Grants → Prop
  frame : Out → Replies → Prop

structure Returned (p : Plan) (o : Out) (rs : Replies) : Prop where
  abi : p.outer.Returns o
  df : o.values[22].get 1=0
  safe : SafeLog rs
  quiet : NoArmedTimer o.store
  frame : p.frame o rs
  object : ∃ g H, g.map Grant.field=Field.all ∧ rs=observations g ∧
    HeapInv p.env o.store H ∧ HeapSys o.store ∧ H.allocs=allocated p.initial.allocs g ∧
    Installed o.store (word p.outer.args 7) (pointers g) ∧ Checked (pointers g)

def Stopped (p : Plan) (tid : Tid) (u : Thread KernelData) (rs : Replies) :=
  Diagnostic.ExitOneAt p.session tid u ∧ SafeLog rs ∧
    ∃ g w m tail, g.map Grant.field=Field.all ∧ ¬Checked (pointers g) ∧
      Diagnostic.Reported w m tail ∧ rs=observations g++tail

structure AllocationAt (p : Plan) (f : Field) (v : Regs) (m : KernelData) (H : HeapState) (g : Grants) : Prop where
  room : Field.Room v m
  input : f.Input v m
  admission : ∀ w, f.Args v w → ∃ tp keep,
    let c : HeapCall := ⟨f.child v w m,p.env,H,tp,keep⟩
    Field.allocSpec.pre c w (f.pushed v m) ∧ ∀ o rs H', HeapTrace c.call.mem.current replyRule rs →
      HeapPost c o H' callocScratch (some ((word c.call.args 7).toNat * (word c.call.args 6).toNat)) → BytesKept c.call.mem o.store H.allocs →
      H'.allocs=(if word o.values 0=0 then H.allocs else (word o.values 0,f.bytes)::H.allocs) →
      (word o.values 0≠0 → Readable o.store (word o.values 0) f.bytes ∧ Writable p.env.code o.store (word o.values 0) f.bytes) →
      p.holds (f.label+1) o.values o.store H' (g++[⟨f,word o.values 0,rs⟩])

structure FinalAt (p : Plan) (v : Regs) (m : KernelData) (H : HeapState) (g : Grants) : Prop where
  snapshot : Guard.Snapshot (pointers g) v m
  state : word v 3=word p.outer.args 7
  read : Readable m (word v 3) 128
  injective : AllInjective m
  slots : ∀ f : Field, f≠.valueCache → memLoad m (word v 3+BitVec.ofNat 64 f.offset) 64=pointers g f
  df : v[22].get 1=0
  heap : HeapInv p.env (Guard.finalStore v m) H
  kernel : HeapSys (Guard.finalStore v m)
  quiet : NoArmedTimer (Guard.finalStore v m)
  footer : ∀ w, word w 4=word v 4 → savedControls w=savedControls v → Footer p.outer w (Guard.finalStore v m)
  frame : ∀ o, p.outer.Returns o → o.store=Guard.finalStore v m → p.frame o (observations g)
  diagnostic : ∀ w, word w 4=word v 4 → w[22]=v[22] → savedControls w=savedControls v →
    ¬Checked (pointers g) → Diagnostic.Ready w (Guard.finalStore v m) p.session ∧
      ∀ tail, Diagnostic.Reported w (Guard.finalStore v m) tail → SafeLog tail

/-- The caller supplies physical invariants at the sixteen actual entries and
    the saved stack/stdio geometry at the final guard. The walk validates the
    lifted instructions, call returns, allocation list and complete history. -/
structure Ready (p : Plan) : Prop where
  task : p.outer.mem.current=some p.tid
  saves : StackWords.Room 6 p.outer
  dim : Field.Has32 (saved p.outer) (word p.outer.args 6) 4096
  start : ∀ w, Started p.outer w → p.holds 1 w (saved p.outer) p.initial []
  allocate : ∀ f v m H g, p.holds f.label v m H g → AllocationAt p f v m H g
  finish : ∀ v m H g, p.holds 17 v m H g → FinalAt p v m H g

def spec : CallsSpec true where
  Ctx := Plan
  pre p v m := p.outer.Holds v m ∧ Ready p
  post := Returned
  exit := Stopped

end ProvableZdr.Llama2c.RunState
