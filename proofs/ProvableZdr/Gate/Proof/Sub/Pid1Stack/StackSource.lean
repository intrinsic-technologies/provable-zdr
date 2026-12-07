import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc
import ProvableZdr.Gate.Census.Prov.PointerFrame

/-! # The stack component from the source record

`InvariantExtra.stack_step`'s statement, from `stack_step_proof` with its two inputs:
pointer stores by `Census.Prov.pointerStore_frame_of_table` (caller-guard
conjunct dropped, `pointerStoreFrame_of_guarded`), crypto CALLs by `cryptoCallApart` (`CryptoApartSrc.lean`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census

namespace Sub.Pid1Stack

/-- The stack component across one accepted edge, from the source record. -/
theorem stack_step_of_source {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es) :
    LiveFrames (h ++ [⟨s, d, u, es⟩]) u ∧ StackSwitchR12 (h ++ [⟨s, d, u, es⟩]) u :=
  Census.Pid1StackCopy.stack_step_proof
    (pointerStoreFrame_of_guarded Census.Prov.pointerStore_frame_of_table) cryptoCallApart
    inv src src.extra.pid1Frames (fun split => (src.past split).1.2.pid1Frames) step

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
