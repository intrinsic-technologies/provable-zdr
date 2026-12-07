import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsCtlWalk

/-! Control-register frame certificates for decoder arms used by the measured engine.
Each command builds a Lean theorem for the entire arm, including memory operands. -/

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl
open X86 X86.Runtime X86.Helpers

set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_1_Opcode_6E
set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_1_Opcode_10
set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_1_Opcode_11
set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_1_Opcode_EF

end ProvableZdr.Gate.Proof.Census.KeepsCtl
