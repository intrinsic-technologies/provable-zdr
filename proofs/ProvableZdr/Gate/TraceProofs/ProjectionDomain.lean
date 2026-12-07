import ProvableZdr.Gate.TraceProofs.Environment
import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.VM.Decisions

/-! Recover the two acting tasks directly from an admitted joint decision and the reached task domain. -/
namespace ProvableZdr.Gate.Proof.Frame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Scheduling or resuming an absent task is rejected. Run and reply consult
the current task, except for actorless SIGCHLD publication. -/
theorem actor_present {e : Edge} {tid : Tid} (who : e.actor = some tid)
    (actual : Engine.step P e.before e.decision = .next e.after e.events) :
    ∃ t, e.before.external.task? tid = some t := by
  cases row : e.before.external.task? tid with
  | some t => exact ⟨t,rfl⟩
  | none =>
    exfalso
    cases d : e.decision <;> rw [d] at actual <;> simp only [Edge.actor,d] at who
    case schedule t =>
      cases Option.some.inj who
      rw [VM.engine_schedule_absent row] at actual
      contradiction
    case resume t answers =>
      cases Option.some.inj who
      have free : ∀ t, e.before.external.task? tid = some t → ∀ ent wait, t.phase ≠ .blocked ent wait := by
        intro task found; rw [row] at found; contradiction
      rw [VM.engine_resume_notBlocked _ _ free] at actual
      contradiction
    case run inputs =>
      simp [Engine.step,who,KernelData.userExecution?,KernelData.taskAt?,row] at actual
    case reply answers =>
      simp [Engine.step,who,KernelData.pendingSyscall?,KernelData.taskAt?,row] at actual
    all_goals contradiction

/-- A real edge with an actor is a turn of PID 1 or of the unique outstanding
child. This includes schedules and resumes when the CPU was idle. -/
theorem actor_of_lifetime {h w tid} {e : Edge} (inv : Invariant installed h e.before w)
    (child : outstandingChild h = some tid) (step : Engine.step P e.before e.decision = .next e.after e.events)
    {who} (actor : e.actor = some who) : who = pid1 ∨ who = tid := by
  obtain ⟨t,found⟩ := actor_present actor step
  have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (show (e.before.external.task? who).isSome = true by simp [found])
  rcases inv.endpoint.refined.lifetime.domain.task who member with init | engine
  · exact .inl init
  · exact .inr (Option.some.inj (engine.trans child))

end ProvableZdr.Gate.Proof.Frame
