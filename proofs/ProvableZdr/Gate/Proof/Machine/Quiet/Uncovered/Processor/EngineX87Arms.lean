import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineDataArms

set_option maxRecDepth 4096

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl

/-! Control frames for x87 decoder arms used in the measured image. -/

set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_0_Opcode_D8
set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_0_Opcode_DB
set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_0_Opcode_DC
set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_0_Opcode_DD
set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_0_Opcode_DE
set_option maxHeartbeats 1600000 in
#keeps_ctl X86.Helpers.Decode_Legacy_0_Opcode_DF

end ProvableZdr.Gate.Proof.Census.KeepsCtl
