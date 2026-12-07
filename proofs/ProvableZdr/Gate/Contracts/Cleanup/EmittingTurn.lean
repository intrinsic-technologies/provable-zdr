import ProvableZdr.Gate.Contracts.Cleanup.EmissionCut
import ProvableZdr.Gate.Contracts.Cleanup.TruncateEffect

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls.Files

/-- The physical open handler supplies the trace and one of the two
truncation transitions. Metadata-to-contents consistency comes from the
source machine invariant. -/
def OpenObservationAt (h : List Edge) (s : KernelState) (w : Cursor) (u : KernelState) (es : List Event) : Prop :=
  ∀ {answers c}, Engine.step P s (.reply answers) = .next u es →
    (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 → c.nr = 2 →
    c.args.arg1 = 0x4070ef → c.args.arg2 = 0x80201 → (Open.Arguments.decode c.args).toRequest.mode = 0 →
    (∀ md, s.external.fileSystem.metadata.get? 7 = some md → (s.external.fileSystem.contents.get? 7).isSome) →
    let e := Edge.mk s (.reply answers) u es
    CleanupCallTrace h w e ∧
      (RetryObservation .truncating e .paused [.wipe,.pause] ∨
        RetryObservation .truncating e .retryTruncate [.sleepFor 1000])

theorem emitting_effect {h s w d u es} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (frame : EmissionFrame h w ⟨s,d,u,es⟩)
    (observed : OpenObservationAt h s w u es)
    (contents : ∀ md, s.external.fileSystem.metadata.get? 7 = some md → (s.external.fileSystem.contents.get? 7).isSome)
    (cut : EmissionCut h ⟨s,d,u,es⟩) :
    let e := Edge.mk s d u es
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  cases cut with
  | child returned => exact returned_child_effect inv frame returned
  | openModel seen pid nr ptr flags mode retry paused pipes =>
    obtain ⟨trace,choices⟩ := observed step seen pid nr ptr flags mode contents
    refine ⟨?_,trace.plan,trace.requests⟩
    rcases choices with done | again
    · exact observed_truncate_effect inv seen pid nr trace done (.inl rfl) frame.process frame.signals
        retry paused frame.edge.files frame.edge.after frame.edge.tty frame.edge.exec frame.memory frame.refined
        frame.noKvm pipes
    · exact observed_truncate_effect inv seen pid nr trace again (.inr rfl) frame.process frame.signals
        retry paused frame.edge.files frame.edge.after frame.edge.tty frame.edge.exec frame.memory frame.refined
        frame.noKvm pipes
  | retry packet phase rem pipes =>
    obtain ⟨effect,plan,nsm,_⟩ := retry_expiry_effect inv step packet phase rem frame.edge
      frame.memory frame.refined frame.process frame.noKvm pipes
    exact ⟨effect,plan,nsm⟩

end ProvableZdr.Gate.Proof.Cleanup
