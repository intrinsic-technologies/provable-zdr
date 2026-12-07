import ProvableZdr.Llama2c.MapWeights.TokensSite

/-! # Content and registers across one malloc site -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

section
variable {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData} (r : Ready p) (lv : Live p g H m)
include r lv
set_option linter.unusedSectionVars false

/-- Content of the pushed store, through the call, onto the continuation's stores. -/
theorem Content.afterCall {F C} {a : Allocation} {v w : Regs} {o : Out} {rs : Replies} {H' : HeapState} {m₀ : KernelData}
    (h : Content p g F C m) (pushed : m=a.pushed v m₀) (out : CallOut p g H a v m₀ w o rs H')
    (nz : word o.values 0≠0) {m' : KernelData} {W : List Range} (fr : KeptBytes o.store m' W)
    (pieces : ∀ x∈W, Piece p (g++[⟨a,word o.values 0,rs⟩]) x) (apart : ∀ x∈F, ∀ y∈W, NumDisjoint x y) :
    Content p (g++[⟨a,word o.values 0,rs⟩]) F C m' := by
  subst pushed
  exact (h.call r lv out.keptCall out.keptAllocs).stores r (out.live nz) fr pieces apart

/-- Content of the calling block's input store: through its own stores and the call. -/
theorem Content.across {F C} {a : Allocation} {v w : Regs} {o : Out} {rs : Replies} {H' : HeapState}
    (h : Content p g F C m) (pieces : ∀ x∈a.writes v++[(word v 4-8,8)], Piece p g x)
    (a1 : ∀ x∈F, ∀ y∈a.writes v++[(word v 4-8,8)], NumDisjoint x y)
    (out : CallOut p g H a v m w o rs H') (nz : word o.values 0≠0) {m' : KernelData} {W : List Range}
    (fr : KeptBytes o.store m' W) (pieces' : ∀ x∈W, Piece p (g++[⟨a,word o.values 0,rs⟩]) x)
    (a2 : ∀ x∈F, ∀ y∈W, NumDisjoint x y) : Content p (g++[⟨a,word o.values 0,rs⟩]) F C m' :=
  (h.stores r lv (Allocation.pushFrame a v m) pieces a1).afterCall r (lv.stores r (Allocation.pushFrame a v m) pieces)
    rfl out nz fr pieces' a2

end

/-- Registers the ABI keeps across an internal malloc. -/
theorem CallOut.regs {p g H a v m w o rs H'} (out : CallOut p g H a v m w o rs H') :
    word o.values 4=word v 4 ∧ word o.values 12=word v 12 ∧ savedControls o.values=savedControls v ∧
      word o.values 3=Allocation.rbxOf a v ∧ word o.values 5=Allocation.rbpOf a v m ∧
      word o.values 13=word v 13 ∧ word o.values 14=Allocation.r14Of a v m ∧ word o.values 15=Allocation.r15Of a v m :=
  ⟨out.rsp,out.saved.2.2.1.trans out.args.object,out.saved.2.2.2.2.2.2.trans out.args.controls,
    out.saved.1.trans out.callee.rbx,out.saved.2.1.trans out.callee.rbp,out.saved.2.2.2.1.trans out.callee.r13,
    out.saved.2.2.2.2.1.trans out.callee.r14,out.saved.2.2.2.2.2.1.trans out.callee.r15⟩

end ProvableZdr.Llama2c.MapWeights
