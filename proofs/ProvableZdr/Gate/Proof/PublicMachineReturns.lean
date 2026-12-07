import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Wire.PublicReturnFrames

namespace ProvableZdr.Gate.Proof
open LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess X86Proofs.VM Spec Spec.Gate LinuxUser Contracts.Wire CallSetup Receive

/-- Both FAIL returns pop the frame at the selected stack pointer. The top
gate_main frame returns to the jump into cleanup. -/
theorem public_machine_returns (start : Pid1OnlyStartEntersMain) (live : Coverage.Pid1LiveFramesOwn)
    (aligned : Pid1RetAlignedOwn) (machine : ReachedMachineInv) : PublicReturnFrames := by
  intro h s w inv sel pc
  exact public_return_frames (live inv) sel pc (aligned inv sel) (fun _ _ main head =>
    gate_main_ret_frame start @Pid1Phase.reply @Pid1Phase.resume live aligned machine inv sel main head)

end ProvableZdr.Gate.Proof
