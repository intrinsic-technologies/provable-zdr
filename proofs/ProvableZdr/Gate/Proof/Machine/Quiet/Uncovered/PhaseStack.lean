import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Census.RunCensus

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Pid1Stack

/-- The RSP interval for every measured row in the dispatcher's fixed frame is a singleton. -/
private theorem phase_intervals :
    (Census.All.allEntries.map (·.1.toNat)).all (fun n =>
      decide (((0x4011b1 ≤ n ∧ n ≤ 0x4057e4) ∨ (0x4057f6 ≤ n ∧ n < 0x405e1f)) →
        rspIn n = (Control.phaseSP, Control.phaseSP))) = true := by
  decide +kernel

/-- Advance the archived stack bounds through the single run edge, then read the row for the
successor. Both endpoints of the interval are the dispatcher's stack pointer. -/
theorem phase_stack_after {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.run i) = .next u es) (after : Control.selected u)
    (pc : ReleasePC.reached u.RIP.toNat = true)
    (band : (0x4011b1 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ u.RIP.toNat ∧ u.RIP.toNat < 0x405e1f)) :
    (u.regValue .rsp).toNat = Control.phaseSP := by
  obtain ⟨_,row,_⟩ := Census.All.stepSpec_of_reached pc
  have member := List.mem_map_of_mem (f := fun p : BitVec 64 × Census.StepKind => p.1.toNat) row
  have singleton := (of_decide_eq_true (List.all_eq_true.mp phase_intervals _ member)) band
  have bounds := pid1RspBounds_step inv src.machine src.extra.stack.toSS src.extra.liveFrames
    src.extra.pid1Frames.2.1 (fun split => (src.past split).1.2.pid1Frames.2.1) step
  have range := rsp_in_of_selected bounds after
  rw [singleton] at range
  exact Nat.le_antisymm range.2 range.1

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
