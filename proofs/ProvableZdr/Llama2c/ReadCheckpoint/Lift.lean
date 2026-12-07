import ProvableZdr.Llama2c.Calls.FaultMap
import ProvableZdr.Llama2c.Calls.Segments

/-! Two adapters for plugging concrete callee contracts into `ReadCheckpoint.Callees` and for stating a
per-task family of contracts as one row. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A non-faulting contract read as one that may fault (with no fault outcome). -/
def relax (T : CallsSpec false) : CallsSpec true where
  Ctx := T.Ctx
  pre := T.pre
  post := T.post
  exit := T.exit
  size := T.size

theorem relax_satisfies {img : Image KernelData} {f : Sym} {T : CallsSpec false} (h : SatisfiesCalls img f T) :
    SatisfiesCalls img f (relax T) := by
  intro limit
  obtain ⟨N,run⟩ := h limit
  refine ⟨N,fun c args m size pre s => ?_⟩
  obtain ⟨t,ent,game⟩ := run c args m size pre s
  exact ⟨t,ent,fun K L tid cur alone α obs acc => Calls.mapEnd (game K L tid cur alone α obs acc)
    (fun _ _ e => .inl e)⟩

/-- A family of contracts indexed by the running task, as one contract whose activation
names the task. It is satisfied when the family has a budget uniform in the task. -/
noncomputable def byTask (T : Tid → CallsSpec true) : CallsSpec true where
  Ctx := Σ tid, (T tid).Ctx
  pre c v m := (T c.1).pre c.2 v m ∧ Calls.ImageFaultMap (T c.1)
  post c := (T c.1).post c.2
  exit c := (T c.1).exit c.2
  size c := (T c.1).size c.2
  faultMap := some Img.instrs.knows
  fault K c := (T c.1).fault K c.2

theorem byTask_satisfies {img : Image KernelData} {f : Sym} {T : Tid → CallsSpec true}
    (budget : ∀ limit, ∃ N, ∀ tid, CallsBudgetAt img f (T tid) limit N) :
    SatisfiesCalls img f (byTask T) := by
  intro limit
  obtain ⟨N,run⟩ := budget limit
  refine ⟨N,fun c args m size pre s => ?_⟩
  obtain ⟨t,entry,game⟩ := run c.1 c.2 args m size pre.1 s
  refine ⟨t,entry,fun K L tid cur alone α obs acc => Calls.mapEnd (game K L tid cur alone α obs acc) ?_⟩
  intro a u endpoint
  rcases endpoint with ordinary | ⟨cert,rs,failed,observed⟩
  · exact .inl ordinary
  · exact .inr ⟨Calls.imageFaultEvidence pre.2 cert,rs,failed,observed⟩

end ProvableZdr.Llama2c.ReadCheckpoint
