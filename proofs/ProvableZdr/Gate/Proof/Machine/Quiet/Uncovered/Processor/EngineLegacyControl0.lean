import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineByteCases

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Helpers X86.Runtime X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

#certify_control_bytes 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Every eight-bit opcode in legacy map 0 preserves the processor control view
once its byte and the current code mode have been read. -/
theorem legacy0Frames (tsc : BitVec 64) (pf : Bool) : ∀ byte, LegacyByteFrame tsc pf false byte := by
  assemble_control_bytes 0 tsc pf

#audit_control_axioms legacy0Frames
end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
