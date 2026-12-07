/- emit-cuts-2: checked skeleton for the cleanup source leaf.  Each field names the
   exact remaining supplier needed to close one handler or successor case. -/
import ProvableZdr.Gate.Proof.Sub.EmitCuts.OpenPipes
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Lifetime
import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryRequest
import ProvableZdr.Gate.Proof.Sub.EmitCuts.KillAttempts
import ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateHistory
import ProvableZdr.Gate.Proof.Sub.EmitCuts.OpenAttempts

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.Skeleton
open Spec Spec.Gate LinuxUser LinuxUserProofs
open ProvableZdr.Gate.Proof
open CleanupReturn

/-- The attempt-history successor at an emitting child kill. -/
def KillAttemptsAt : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → NetworkDecision d = false →
    engineTurn s d = false → gateSite h s d = .cleanup → ¬ Cleanup.ReleaseTurn s d →
    Engine.step P s d = .next u es → Emitting h s d → ¬ GateCase.Covered h s d →
    Cleanup.IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 62 →
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩]))

private theorem cleanupEffect (classify : Cleanup.C1.C1Classify) (close : Cleanup.C1.CloseInput) (wake : Cleanup.C1.RetryWake)
    (phase : Cleanup.C1.RetryPhase) (remaining : Cleanup.C1.RetryRemaining) (child : KillAttemptsAt) :
    CleanupEffectAt := by
  intro h s w d u es c inv mi net engine site cut step emit uncovered issued
  by_cases nr : c.nr = 3
  · exact closeEffect inv mi site step emit issued nr
      (close inv mi (machineInv_step inv mi step) site step emit issued nr)
  by_cases sleep : c.nr = 230
  · have target := machineInv_step inv mi step
    obtain ⟨_, _, ⟨packet⟩⟩ := wake inv mi target site step emit issued sleep
    exact retryEffect inv mi step issued packet (phase inv mi target site step emit issued sleep packet)
      (remaining inv mi target site step emit issued sleep packet)
  have numbers := issued_number cleanupIssuedPc_closed pauseWaitsAt_closed inv mi (machineInv_step inv mi step)
    net engine site step emit uncovered issued
  have storage : Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u ∧
      Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
    by_cases killed : c.nr = 62
    · obtain ⟨_, rfl⟩ := Cleanup.C1.kill_reply inv issued killed
      have kept := HandlerWalks.kill_storage inv mi step issued.observed issued.parent killed
      exact ⟨kept.images, kept.backing, kept.privateWrites⟩
    · by_cases wait : c.nr = 61
      · exact waitStorage inv mi step issued.observed issued.parent wait
      · have openNr : c.nr = 2 := by simpa [cleanupNumbers,nr,sleep,killed,wait] using numbers
        have target := machineInv_step inv mi step
        obtain ⟨a,rfl⟩ := Cleanup.C1.openReply inv mi target site step emit issued openNr
        obtain ⟨ptr,flags,mode⟩ := openCallArgs inv mi target site step emit issued openNr
        have kept := openStorage inv mi step issued.observed issued.parent openNr
          (Cleanup.truncate_arguments ptr flags mode)
        exact ⟨kept.images,kept.backing,kept.privateWrites⟩
  have notClosed : ¬ Cleanup.InputClose h ⟨s,d,u,es⟩ := by
    rintro ⟨_,_,_,_,_,seen,_⟩
    cases Option.some.inj (issued.observed.symm.trans seen)
    exact nr rfl
  have cut' := Cleanup.classify_of_case issued (classify inv mi (machineInv_step inv mi step) net engine site
    step emit uncovered issued notClosed)
  exact ⟨pendingOfCut inv mi step issued cut', attemptsOfCut inv mi step issued cut'
    (fun mem => by
      rcases (show c.nr = 61 ∨ c.nr = 62 by simpa using mem) with wait | kill
      · exact waitAttempts inv mi site step emit issued wait
      · exact child inv mi net engine site cut step emit uncovered issued kill), storage.1, storage.2.1, storage.2.2, cleanupLifetime inv mi step issued numbers,
    Cleanup.C1.killReturned inv step issued⟩

/-- The monitor has left its retry phase before a subsequent emitting open. -/
def OpenNotRetry : Prop := ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s →
    MachineInv u → gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → Cleanup.IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 2 →
    (monAt installed h).session.phase ≠ .retryTruncate

/-- The complete named supplier interface for the cleanup source leaf. -/
structure Remaining : Prop where
  closeInput : Cleanup.C1.CloseInput
  timerPhase : TimerPhase
  openNotRetry : OpenNotRetry

/-- Checked assembly of the source leaf from the named handler and successor suppliers. -/
theorem source_leaf
    {h : List Edge} {s : KernelState} {w : Cursor}
    (remaining : Remaining)
    (d : Decision)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (site : gateSite h s d = .cleanup) (cut : ¬Cleanup.ReleaseTurn s d) :
    GatePost .cleanup h s w d := by
  have wake : Cleanup.C1.RetryWake := retryWake_of_source remaining.timerPhase timerRequest
  have phase : Cleanup.C1.RetryPhase := retryPhase_of_source remaining.timerPhase
  have openPhase : Cleanup.C1.OpenPhase := fun inv mi target site step emit issued nr =>
    ⟨remaining.openNotRetry inv mi target site step emit issued nr,
      TruncateLoop.open_not_paused inv mi target site step emit issued nr⟩
  have classify : Cleanup.C1.C1Classify := Cleanup.C1.c1Classify_of cleanupIssuedPc_closed pauseWaitsAt_closed
    remaining.closeInput Cleanup.C1.waitChildReturn Cleanup.C1.killResult Cleanup.C1.childReturnSilence
    wake phase RetryRemaining.retryRemaining retryNoGatePipes Cleanup.C1.openReply
    openCallArgs openPhase openNoGatePipes
  exact notReleaseTurn_of_inputs stepSafe (fun inv mi step => machineInv_step inv mi step)
    (fun inv mi target step quiet => cut_arrival inv mi target step quiet)
    (fun inv mi target step quiet cut => effect_machine_fields inv mi target step quiet cut)
    (fun inv mi target step => effect_edge_facts inv mi target step)
    cleanupIssuedPc_closed pauseWaitsAt_closed classify (cleanupInputsAt_of
      (cleanupEffect classify remaining.closeInput wake phase
        RetryRemaining.retryRemaining
        (fun inv mi _ _ site _ step emit _ issued nr => killAttempts inv mi site step emit issued nr))) inv src net engine site cut

end ProvableZdr.Gate.Proof.Sub.EmitCuts.Skeleton
