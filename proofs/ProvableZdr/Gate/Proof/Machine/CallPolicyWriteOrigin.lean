import ProvableZdr.Gate.Contracts.Launch.MarkerImage
import ProvableZdr.Gate.Contracts.Launch.ForkDispatchOrigin
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Inverting an accepted completion with a still-blocked caller identifies the handler
outcome. A normal return first resumes the pending caller, and delivery preserves waits. -/
theorem completionBlocked {s u : KernelState} {tid : Tid} {r : Syscalls.Result} {es t entry wait}
    (completed : Engine.completeSyscall P s tid r = .next u es)
    (ready : Files.DeliveryReady r.kernel) (ordinary : Walk.NoRestore r.outcome)
    (row : u.external.task? tid = some t) (phase : t.phase = .blocked entry wait) : r.outcome = .blocked := by
  cases out : r.outcome with
  | blocked => rfl
  | exits =>
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    split at completed <;> try contradiction
    split at completed <;> try contradiction
    rename_i exited
    cases completed
    simp [row, Task.exitWork, phase] at exited
  | returns value =>
    obtain ⟨task, found, held⟩ := (ScheduleRows.complete ready ordinary.1 completed).waits
      tid entry wait ⟨t, row, phase⟩
    simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
    split at completed <;> try contradiction
    -- lean-x86: a returned restart code ends at one of two gaps.
    split at completed
    · exact absurd completed ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases pending : r.kernel.pendingSyscall? tid with
    | none => simp [pending] at completed
    | some ref =>
      obtain ⟨_, hit, calling⟩ := pendingSyscall_lookup ref
      cases Option.some.inj (hit.symm.trans found)
      rw [calling] at held
      contradiction
  | executes ip sp => exact (ordinary.2 ip sp out).elim
  | restores ctx fp => exact (ordinary.1 ctx fp out).elim

end ProvableZdr.Gate.Proof.CallPolicy
