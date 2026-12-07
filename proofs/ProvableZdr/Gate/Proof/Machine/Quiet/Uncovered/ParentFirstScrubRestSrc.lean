import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.ScrubRecord
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadReturnLate
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack

/-! # The first record-scrub instruction from its three remaining sources, LOAD closed

`WeightsSrc.first_scrub_rest_src` with the LOAD arm's input supplied by
`Create.cryptoReturnStores` (`ParentLoadReturnLate`, from the `Crypto.LateCalls` setups).

* `stepFacts_closed`: the WEIGHTS carrier's step facts, with the GCM-open wrapper on each history
  from the same LOAD setups (`LoadCallsOn.openGcm`), not from the global `AtCall`;
* `mainStackSrc`: main's stack at the WEIGHTS marker, from `Pid1Entries.main_rsp_src`;
* `first_scrub_rest_of_file`: `ParentFirstScrub.first_scrub_rest` from the one remaining input, the
  model file at the record point (`WeightsFileAtRecordSrc`).

`first_scrub_rest_of_weights` keeps the earlier three-input form. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The WEIGHTS carrier's step facts at every source, the GCM-open wrapper from the LOAD setups. -/
theorem stepFacts_closed : Receive.WeightsStepFacts (fun g t => SourceFacts g t) :=
  stepFacts_of_open fun inv src =>
    (QuietRest.ParentWire.Create.loadCalls_of_src QuietRest.ParentWire.Create.loadSetupsSrc inv src).openGcm

/-- Main's stack at the WEIGHTS marker. -/
theorem mainStackSrc : MainStackSrc := fun inv src sel pc =>
  Pid1Entries.main_rsp_src inv src sel (by rw [pc]; unfold Receive.MainRows.InMainBody; decide)

/-- `ParentFirstScrub.first_scrub_rest` from the model file at the record point. -/
theorem first_scrub_rest_of_file (file : WeightsFileAtRecordSrc)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s) (hist : h ≠ [])
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (from_ : s.RIP.toNat ∈ [0x400e2a, 0x400fa9, 0x401000]) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w :=
  QuietRest.ParentWire.FirstScrub.first_scrub_rest_of_inputs
    QuietRest.ParentWire.Create.cryptoReturnStores
    (weightsScrubRecord_with stepFacts_closed file mainStackSrc) inv src hist sel run quiet on pc from_

end ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
