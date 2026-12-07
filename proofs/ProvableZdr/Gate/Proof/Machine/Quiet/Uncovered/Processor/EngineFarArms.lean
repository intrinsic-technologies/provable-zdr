import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsCtlMWalk
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCpuPrivileged

/-! Long-mode control preservation through IRET and far CALL/JMP.
Hardware task switches fault at the long-mode guard. Same-privilege transfers can complete. -/

set_option maxRecDepth 4096

namespace ProvableZdr.Gate.Proof.EngineCpu
open LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.SpecMRun
open X86 X86.Runtime X86.Helpers

end ProvableZdr.Gate.Proof.EngineCpu

namespace ProvableZdr.Gate.Proof.Census.KeepsCtlM

set_option maxHeartbeats 1600000 in
#keeps_ctlm X86.Helpers.Task_Switch
set_option maxHeartbeats 1600000 in
#keeps_ctlm X86.Helpers.Decode_Legacy_0_Opcode_CF
set_option maxHeartbeats 1600000 in
#keeps_ctlm X86.Helpers.Decode_Legacy_0_Opcode_FF

end ProvableZdr.Gate.Proof.Census.KeepsCtlM
