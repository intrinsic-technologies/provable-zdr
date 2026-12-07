import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- The four instructions before the table JMP, beginning at MOV RBX,RDI. -/
def dispatcherGuardPath : InstructionPath :=
  ⟨fun i => dispatcherPath.pc (11+i),4⟩

/-- The record-tag check at LOAD, through the fallthrough which prepares
the pointer input to the SEC1 decoder. -/
def loadTagPath : InstructionPath :=
  ⟨fun i => (#[0x401dc5,0x401dcc,0x401dd2] : Array (BitVec 64))[i]?.getD 0,2⟩

set_option maxRecDepth 8192 in
theorem dispatcher_guard_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming dispatcherGuardPath :=
  NoExceptionalIncoming.of_transfers (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) coverage

set_option maxRecDepth 8192 in
theorem dispatcher_guard_incoming_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h dispatcherGuardPath :=
  transfers.noExceptional inv (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem load_tag_incoming_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h loadTagPath :=
  transfers.noExceptional inv (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)

end ProvableZdr.Gate.Proof.CallSetup
