import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Proof.Files.ChildIdentityCall
import ProvableZdr.Gate.Proof.Files.Reply

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

private theorem unselect (k : KernelData) : CopyFrame k {k with current := none} :=
  ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩

/-- After a blocked syscall the engine may refresh the caller's rseq task flag
and clear the selected task. An exiting result uses the handler's kernel. -/
theorem stopped_complete_frame {p : Machine.Platform} {s u : KernelState} {r : Result} {tid es}
    (out : r.outcome = .blocked ∨ r.outcome = .exits)
    (step : Engine.completeSyscall p s tid r = .next u es) : CopyFrame r.kernel u.external := by
  unfold Engine.completeSyscall Rseq.guardTransition at step
  rcases out with h | h <;> rw [h] at step <;> dsimp only at step
  all_goals repeat' first
    | contradiction
    | (cases step; first
        | exact .refl _
        | exact unselect _
        | exact (CopyFrame.modifyTask _ _ _).trans (unselect _))
    | split at step

private theorem pause_body {ctx last : Context} {out}
    (ran : Pause.execute.run ctx = .ok (out,last)) : CopyFrame ctx.kernel last.kernel ∧ out = .blocked := by
  unfold Pause.execute block at ran
  obtain ⟨entry,mid,read,updated⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Files.OpenExecution ProvableZdr.Gate.Proof.Files.bind_ok) ran
  obtain ⟨val,finish,changed,done_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Files.OpenExecution ProvableZdr.Gate.Proof.Files.bind_ok) updated
  cases done_
  have getEntry : CopyAction getSyscallEntry := by
    unfold getSyscallEntry
    apply CopyAction.seq CopyAction.task
    intro t
    cases t.phase <;> first | apply CopyAction.ret | apply CopyAction.stop
  exact ⟨(getEntry read).trans (CopyAction.task_update _ changed),rfl⟩

/-- Pause saves the blocked call and performs no driver sweep. -/
theorem pause_dispatch {k raw answers cpu result} (ran : Syscalls.execute k 34 raw answers cpu = .ok result) :
    CopyFrame k result.kernel ∧ result.outcome = .blocked := by
  have which : catalog.lookup 34 = some (fun _ => Pause.execute) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair done_
  obtain ⟨out,last⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at done_
  obtain ⟨out,mid,actual,finished⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Files.OpenExecution ProvableZdr.Gate.Proof.Files.bind_ok) done_
  obtain ⟨frame,rfl⟩ := pause_body actual
  cases finished
  exact ⟨frame,rfl⟩

end ProvableZdr.Gate.Proof.Files
