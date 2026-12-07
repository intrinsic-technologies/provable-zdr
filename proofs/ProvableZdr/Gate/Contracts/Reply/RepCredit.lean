import ProvableZdr.Gate.Contracts.Wire.Memory
import ProvableZdr.Gate.Contracts.Wire.AttestEvents
import ProvableZdr.Gate.LinuxLemmas.Close
import LinuxUserProofs.VM.GrowingStacks
import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs
open LinuxUser.Socket LinuxUser.Syscalls.Socket.Message ProvableZdr.Gate.Contracts.Wire

/-- An accepted resume exposes precisely the result returned by the syscall runner. -/
theorem accepted_resume {s u : KernelState} {ans es r}
    (ran : Syscalls.run s.external ans (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r)
    (step : Engine.step P s (.resume pid1 ans) = .next u es) :
    u.external = r.kernel ∧ es = r.events := by
  let held := match s.external.currentTask? with
    | some t => match t.phase with
      | .syscall _ | .trapped _ => true
      | .user => (Machine.ThreadContext.capture s).inShadow
      | .parked _ | .starting _ _ | .blocked _ _ | .interrupted _ _ | .exiting _ | .exec => false
    | none => false
  generalize notifying : (s.external.current.isNone && s.external.notifyingChild.isSome) = notify
  generalize exiting : (s.external.task? pid1).any
    (fun t => t.exitWork.isSome || (s.external.process? t.process).any (·.groupExit.isSome)) = killing
  simp only [Engine.step,notifying,exiting,ran] at step
  change (if notify then .reject else if killing then .reject else if held then .reject else
    Rseq.guardTransition s.external r.kernel (fun _ => .next {s with external := r.kernel} r.events)) =
    Step.Result.next u es at step
  cases notify <;> cases killing <;> cases h : held <;> simp [h,Rseq.guardTransition] at step
  split at step
  · obtain ⟨rfl,rfl⟩ := step
    exact ⟨rfl,rfl⟩
  · contradiction

end ProvableZdr.Gate.Contracts.Reply
