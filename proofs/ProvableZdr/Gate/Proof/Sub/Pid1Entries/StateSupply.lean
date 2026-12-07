import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateStep
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCalls
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls

/-! # `StateStep` from the output spill word and the remaining store groups

`stateStep_of` with its crypto and copy-out premises supplied: `stateCryptoApart_of` from
`Sub.Pid1Stack.cryptoOutputRegisters` and `stateIssue` from the output spill
word (`Sub.Kept.SlotCalls.OutputSpill`, as for the child slot). Left as premises: the store
groups `gate_phase`'s loops (`phase`), `memset`/`memcpy`/`Request::cleanup` (`lib`) and the
cleanup's lane clear `0x40042e` (`cleanup`), whose range facts come from the PID-1 table, and
`FailLaneRbx`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser CallSetup
open Sub.Kept

theorem stateStep_of_spill (spill : SlotCalls.OutputSpill)
    (phase : ∀ pc ∈ SlotLoose.phaseLoopPCs, StateKeeps pc)
    (lib : ∀ pc ∈ SlotLoose.libStorePCs, StateKeeps pc)
    (cleanup : StateKeeps 0x40042e) (rbx : FailLaneRbx) : StateStep :=
  stateStep_of (stateLoose_of (SaveCalls.phaseSaveApart_of spill) phase lib cleanup rbx)
    (fun inv parts past call a q => stateCryptoApart_of Sub.Pid1Stack.cryptoOutputRegisters
      inv parts past call a q)
    (stateIssue spill)

end ProvableZdr.Gate.Proof.Pid1Entries.State
