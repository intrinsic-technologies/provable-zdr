import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPauseRetry

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Retrying the selected pre-exec child's pause retains its incarnation,
including the interrupt return saved for the next real schedule. -/
theorem track_pause_resume {h s w u answers es tid task entry} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  have actor {c} (seen : (Edge.mk s (.resume tid answers) u es).call = some c) : c.tid = tid :=
    (Contracts.Attempt.call_resume (e := ⟨s,.resume tid answers,u,es⟩) rfl seen).1
  apply track_child_event (d := .resume tid answers) inv mi machines past old other
    (TaskBound.of_domain inv.endpoint.refined.lifetime.domain tid task other found) (fun _ eq => nomatch eq)
    (fun _ => actor) step
  intro pre f tail p ph v birth before mf ran walk
  rcases walk.last.1.2 gate task entry .pause found blocked with ⟨ip,nr,_⟩ | ⟨_,_,_,_,bad⟩
  · have saved : taskResume? s tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩ := by
      simp [taskResume?,found,blocked]
    obtain ⟨j,rfl⟩ := reporter_of_saved (n := 34) walk.last saved (by rw [ip]; decide) nr (by decide) (by decide) gate
    exact ⟨.reporter j,rfl,(pause_resume_row walk.last mi found blocked step).1⟩
  · cases bad

end ProvableZdr.Gate.Proof.Extra.ChildTrack
