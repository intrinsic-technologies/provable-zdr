import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser

/-- Caller-side paths from the session pointer load through each call to record_phase. -/
inductive PhaseCaller where
  | attest | weights | ready | requestOrEnd | reply | load

private def PhaseCaller.pcs : PhaseCaller → Array (BitVec 64)
  | .attest => #[0x400d32,0x400d39,0x400d40,0x400d45,0x400d48]
  | .weights => #[0x400da8,0x400daf,0x400db6,0x400dbb,0x400dbe]
  | .ready => #[0x400e30,0x400e37,0x400e3e,0x400e43,0x400e45]
  | .requestOrEnd => #[0x400e89,0x400e90,0x400e97,0x400e9a,0x400e9d]
  | .reply => #[0x400eb5,0x400ebc,0x400ec3,0x400ec8,0x400eca]
  | .load => #[0x400fb8,0x400fbf,0x400fc6,0x400fcb,0x400fce]

def PhaseCaller.path (site : PhaseCaller) : InstructionPath :=
  ⟨fun i => site.pcs[i]?.getD 0,4⟩

def PhaseCaller.callPC (site : PhaseCaller) := site.path.pc 4

set_option maxRecDepth 8192 in
theorem phase_caller_incoming_on (site : PhaseCaller) {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h site.path :=
  transfers.noExceptional inv (p := site.path)
    (by unfold ProtectedInterior; cases site <;> decide +kernel) (by cases site <;> decide +kernel)

end ProvableZdr.Gate.Proof.CallSetup
