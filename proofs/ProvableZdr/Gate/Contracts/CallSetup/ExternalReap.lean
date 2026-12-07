import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

private theorem reap_observations (s : KernelState) (pid : ProcessId) :
    let u := {s with external := s.external.reapProcess pid}
    Control.scrubContext u = Control.scrubContext s ∧ ∀ a, Control.gateByte u a = Control.gateByte s a := by
  dsimp only
  unfold Control.scrubContext Control.gateByte KernelData.task?
  simp only [KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  cases found : s.external.tasks[pid1]? with
  | none => exact ⟨by first | rfl | trivial,fun _ => rfl⟩
  | some task =>
    cases ph : task.phase <;> simp only [ph,Option.map_some,bind,Option.bind,KernelData.space?] <;>
      first | exact ⟨by first | rfl | trivial,fun _ => by first | rfl | trivial⟩ | skip
    rename_i entry wait
    cases wait <;> try (simp only [ph]) <;> first | exact ⟨by first | rfl | trivial,fun _ => by first | rfl | trivial⟩ | skip
    rename_i which addr usage
    cases which <;> try (simp only [ph]) <;> first | exact ⟨by first | rfl | trivial,fun _ => by first | rfl | trivial⟩ | skip
    rename_i wanted
    by_cases eq : wanted = pid.leaderTid <;> simp [eq,ph]

/-- An accepted external reap can mark a blocked child wait stale. It
retains every parent byte and the active or parked instruction context. -/
theorem external_reap_frame {s u pid es} (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Control.scrubContext u = Control.scrubContext s ∧ ∀ a, Control.gateByte u a = Control.gateByte s a := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i k got
  cases step
  unfold KernelData.reapExternal at got
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
  obtain ⟨_,_,_,_,rfl⟩ := got
  exact reap_observations s pid

end ProvableZdr.Gate.Proof.CallSetup
