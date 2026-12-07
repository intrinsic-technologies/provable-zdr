import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- An ordinary return needs a live caller for the driver sweep.  Other
outcomes pass through unchanged. -/
def SafeHandlerResult : Except Stop (Outcome × Context) → Prop
  | .error why => Boot.QuietStop why
  | .ok (.returns _, last) => ∃ task, last.kernel.currentTask? = some task ∧ VM.NoKvm last.kernel
  | .ok _ => True

/-- The concrete handler's obligation at a selected saved entry. -/
def HandlerAt (nr : BitVec 64) (body : Handler) : Prop :=
  ∀ {h s w tid answers}, Invariant installed h s w → SourceFacts h s →
    ∀ call : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some call →
    engineTurn s (.reply answers) = false → Engine.syscallNumber call.entry.context = nr →
    SafeHandlerResult ((body (Engine.syscallArguments call.entry.context)).run
      {kernel := s.external, answers, cpu := Engine.cpuInfo P})

private theorem swept_ok {body : SysM Outcome} {c last : Context} {out}
    (ran : body.run c = .ok (out, last)) (safe : SafeHandlerResult (.ok (out, last))) :
    (withDriverReleaseOnReturn body).run c = .ok (out, last) := by
  unfold withDriverReleaseOnReturn
  rw [StateT.run_bind, ran]
  dsimp only [bind, Except.bind]
  cases out <;> try rfl
  obtain ⟨task, caller, clean⟩ := safe
  have who : getCurrentTask.run last = .ok (task, last) := by
    simp only [getCurrentTask, StateT.run_bind, StateT.run_get, pure_bind, caller]
    rfl
  change (do
    let caller ← getCurrentTask
    Driver.releaseUnheld caller.space
    pure (.returns _ : Outcome)).run last = _
  rw [StateT.run_bind, who]
  dsimp only [bind, Except.bind]
  change ((Driver.releaseUnheld task.space).run last >>= fun pair => .ok (_, pair.2)) = _
  have release : (Driver.releaseUnheld task.space).run last = .ok ((), last) :=
    VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced
  rw [release]
  rfl

theorem stopped_of_handler {n : BitVec 64} {body : Handler}
    (which : catalog.lookup n = some body) (safe : HandlerAt n body) : Stopped n := by
  intro h s w tid answers stop inv src call pending turn nr refused
  let c : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  let op := body (Engine.syscallArguments call.entry.context)
  have hs : SafeHandlerResult (op.run c) := safe inv src call pending turn nr
  change execute _ _ _ _ _ = _ at refused
  simp only [execute, which, runOutcome] at refused
  change ((withDriverReleaseOnReturn op).run c >>= _) = .error stop at refused
  cases ran : op.run c with
  | error why =>
    have swept : (withDriverReleaseOnReturn op).run c = .error why := by
      unfold withDriverReleaseOnReturn
      rw [StateT.run_bind, ran]
      rfl
    rw [swept] at refused
    cases refused
    rwa [ran] at hs
  | ok pair =>
    obtain ⟨out, last⟩ := pair
    rw [ran] at hs
    rw [swept_ok ran hs] at refused
    cases rest : last.answers <;> simp [rest, bind, Except.bind, pure, Except.pure] at refused
    cases refused
    exact .input _

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
