import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsCtlUWalk

/-! User-mode control preservation for complete privileged decoder arms. -/

namespace ProvableZdr.Gate.Proof.Census.KeepsCtlU

set_option maxHeartbeats 1600000 in
#keeps_ctlu X86.Helpers.Decode_Legacy_1_Opcode_06
set_option maxHeartbeats 1600000 in
#keeps_ctlu X86.Helpers.Decode_Legacy_1_Opcode_20
set_option maxHeartbeats 1600000 in
#keeps_ctlu X86.Helpers.Decode_Legacy_1_Opcode_22
set_option maxHeartbeats 1600000 in
#keeps_ctlu X86.Helpers.Decode_Legacy_1_Opcode_01

end ProvableZdr.Gate.Proof.Census.KeepsCtlU
