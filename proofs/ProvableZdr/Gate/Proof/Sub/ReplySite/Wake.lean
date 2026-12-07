import ProvableZdr.Gate.Proof.Sub.ReplySite.Saved
import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Contracts.Reply.ReleaseQuiet
import ProvableZdr.Gate.Proof.WriteReleaseSleep

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- At a saved release sleep the stack timespec is the deadline retained by the waiting monitor. -/
def SavedDeadline : Prop :=
  ∀ {h s w entry}, Invariant installed h s w → siteAt h s = .reply →
    Contracts.Reply.SavedEntry s entry → (Engine.syscallNumber entry.context).toNat = 230 →
    ∃ k i due f, (monAt installed h).session.phase = .waitingToReply k i due f ∧
      timespec s 0x44bfb0 = some due

/-- The accepted timer expiry both advances the monitor and preserves the packet plan and cursor. -/
theorem release_wake (deadline : SavedDeadline) {h s w answers u es task entry timer}
    (inv : Invariant installed h s w) (owner : siteAt h s = .reply)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep timer))
    (number : (Engine.syscallNumber entry.context).toNat = 230)
    (ran : Engine.step P s (.resume pid1 answers) = .next u es) :
    Emitting h s (.resume pid1 answers) ∧ DecisionCoverage h s w (.resume pid1 answers) (SendCall h w) := by
  have held : Contracts.Reply.SavedEntry s entry := ⟨task, found, .inr ⟨_, blocked⟩⟩
  have on := saved_sleep_span inv owner held number
  have off := pid1_resume_off_cpu found blocked ran
  obtain ⟨ret, _, clock, absolute, arg3, _⟩ := SealSite.release_issue inv found (.inr (.inl ⟨_, blocked⟩)) on
  obtain ⟨k, i, due, f, waiting, bytes⟩ := deadline inv owner held number
  obtain ⟨idx, q, t, killAt, active, attempt, start, deadlines⟩ :=
    SealSite.waiting_deadline inv.endpoint.monitor waiting
  have requested : timespec s (Engine.syscallArguments entry.context).arg3 = some due := arg3 ▸ bytes
  obtain ⟨_, _, _, _, _, _, _, rfl, call, log, _, _⟩ :=
    Contracts.Reply.release_sleep_packet inv rfl found blocked off number ran
  have emits := release_wake_emits ran found blocked call clock absolute log
    active attempt start deadlines requested waiting
  obtain ⟨step, empty, effect, plan, nsm⟩ := Contracts.Reply.release_sleep_quiet inv rfl found
    blocked off ret number clock absolute active attempt start deadlines requested waiting owner ran
  exact ⟨emits, .quiet step empty effect plan nsm⟩

/-- The kernel wait recorded with syscall 230 is a sleep. Each other wait kind determines
a different syscall number, including a credit-blocked sender. -/
private theorem blocked_sleep {h s w task entry wait} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (number : (Engine.syscallNumber entry.context).toNat = 230) : ∃ timer, wait = .sleep timer := by
  have args := inv.sourceFacts.extra.stop.pid1WaitArgs found blocked
  cases wait with
  | sleep timer => exact ⟨timer, rfl⟩
  | socket sk =>
    exfalso
    cases sk <;> (try (rename_i v; cases v)) <;> (try simp only [Extra.KernelStop.ParentWaitArgs] at args) <;>
      first
        | exact absurd ((inv.pid1_blocked_send_number found blocked).symm.trans number) (by decide)
        | exact SealSite.number_ne number args (by decide)
        | exact SealSite.number_ne number args.1 (by decide)
  | _ =>
    exfalso
    (try simp only [Extra.KernelStop.ParentWaitArgs] at args) <;>
      first
        | exact SealSite.number_ne number args (by decide)
        | exact SealSite.number_ne number args.1 (by decide)

theorem sleep_resume (deadline : SavedDeadline) : SleepResume := by
  intro h s w answers u es c inv owner ran _ call _ nr
  obtain ⟨task, entry, wait, found, blocked, _, savedNr⟩ := SealSite.call_resume call
  have number := savedNr.symm.trans nr
  obtain ⟨timer, rfl⟩ := blocked_sleep inv found blocked number
  exact (release_wake deadline inv owner found blocked number ran).2

end ProvableZdr.Gate.Proof.Sub.ReplySite
