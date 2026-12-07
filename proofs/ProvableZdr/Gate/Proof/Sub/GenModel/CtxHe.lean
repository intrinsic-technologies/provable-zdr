import ProvableZdr.Gate.Proof.Sub.GenModel.CtxStep
import ProvableZdr.Gate.Proof.Sub.GenModel.CtxTrapStep
import ProvableZdr.Gate.Proof.Sub.GenModel.StepSplit
import ProvableZdr.Gate.Proof.Sub.GenModel.HeFrame
import ProvableZdr.Gate.Proof.Sub.GenModel.NoInfo

/-!
# Context frames of the rest of the step (`CP1`)

For `TrapContextReady`: after a page fault raised in user mode with a clean thread context
(`CP1.X86.Helpers.Fetch_And_Execute`), the rest of the step keeps user mode and the clean context:
the rest of the `try` (`stepAfter`), the trace (`stepEnd`), and exception handling (`hePre`,
`heTail`, `heEnd`, with the `try` of `Handle_Exception` passing on every error that is not an
exception record), the rest of the step's handler (`shTail`), and the reads of event delivery
(`Should_Push_Error_Code`, `Flags_To_Save_On_Exception`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

set_option Elab.async false

#gmctx_features lazy reader
#gmctx_matchers_of ProvableZdr.Gate.Proof.Sub.GenModel.FrameStep
#gmctx_frame LinuxUserProofs.Generated.Frame.P1 LinuxUserProofs.Generated.CP1
#gmctx LinuxUserProofs.Generated.StepSplit.stepAfter
#gmctx LinuxUserProofs.Generated.StepSplit.stepEnd
#gmctx LinuxUserProofs.Generated.HeSplit.hePre
#gmctx LinuxUserProofs.Generated.HeSplit.heTail
#gmctx LinuxUserProofs.Generated.HeSplit.heEnd
#gmctx LinuxUserProofs.Generated.StepSplit.shTail
#gmctx X86.Helpers.Should_Push_Error_Code
#gmctx X86.Helpers.Flags_To_Save_On_Exception
#gmctx_frame_off
