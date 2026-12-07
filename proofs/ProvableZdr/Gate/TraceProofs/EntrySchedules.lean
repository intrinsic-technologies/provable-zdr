import ProvableZdr.Gate.Proof.FaithfulFacts
import ProvableZdr.Gate.TraceProofs.Replay

/-! Remove a finite prefix of accepted schedules of the already selected child. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser ProvableZdr.Gate.Proof

/-- The edge for a schedule that selects the already current task. -/
abbrev currentSchedule (s : KernelState) (tid : Tid) : Edge := ⟨s, .schedule tid, s, []⟩

/-- An accepted schedule of the current task is a no-op, including the accepted kernel phases. -/
theorem schedule_current {s u : KernelState} {tid : Tid} {events : List Event}
    (current : s.external.current = some tid)
    (next : Engine.step P s (.schedule tid) = .next u events) : u = s ∧ events = [] := by
  cases ref : s.external.taskAt? tid with
  | none => simp [Engine.step, current, Engine.schedule, ref] at next
  | some t =>
    cases phase : t.task.phase <;> simp [Engine.step, current, Engine.schedule, ref, phase] at next <;>
      exact ⟨next.1.symm, next.2⟩

end ProvableZdr.Gate.FrameProofs
