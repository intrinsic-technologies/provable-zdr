import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePending
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalk
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Assembly

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs
open CryptoBridge Pid1OpenSites.Launch
open ProvableZdr.Gate.Proof.Launch (PrepStage Pipe2Which PendingPipe2 PendingPipeWrite PendingPipeClose
  PipesState)

private theorem saved_not_solo {h s task entry nr} (saved : SavedCall h s task entry nr) :
    ¬ Solo pid1 s := by
  intro solo
  obtain ⟨t, found, user⟩ := solo.user
  cases Option.some.inj (found.symm.trans saved.found)
  rcases saved.saved with held | ⟨_, held⟩ <;> rw [held] at user <;> cases user

theorem prepare_pending (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) {h s w task entry nr} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry nr) (prep : Prepare h s) : PreClock h ∧ PreparePending h s := by
  obtain ⟨pre,walk⟩ := good_all (fun inv => (source inv).machine)
    (fun inv => Pid1Prov.prepInv_of_source inv (source inv)) starting inv prep
  refine ⟨pre,?_⟩
  cases walk with
  | pre solo | panic solo => exact (saved_not_solo saved solo).elim
  | body _ body => exact (saved_not_solo saved body.solo).elim
  | prep st => exact pending_of_stage st (saved_not_solo saved)

/-- Each saved PendingPipe2.call in prepare is still a selected syscall. A resume would
require the same source task to hold a blocked entry. -/
theorem prepare_reply {e : Edge} {c} (call : e.call = some c) (who : c.tid = pid1)
    (pending : KernelData.PendingSyscall e.before.external pid1) : ∃ answers, e.decision = .reply answers := by
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · exact ⟨a,dec⟩
  · obtain ⟨_,t,en,wait,found,blocked,_⟩ := Contracts.Attempt.call_resume dec call
    rw [who] at found
    have same : pending.task = t := Option.some.inj ((Option.get_mem pending.present).symm.trans found)
    have ph := Cleanup.phase_of_pending pending
    rw [same,blocked] at ph
    cases ph

/-- The header projection shared with the proof of LaunchStarting. -/
def PrepareHeaderFresh : Prop :=
  ∀ {h s w i q}, Invariant installed h s w → Control.selected s → s.RIP = 0x400eb5 →
    Active h i q → q.pipes = #[] ∧ q.inputClosed = false

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
