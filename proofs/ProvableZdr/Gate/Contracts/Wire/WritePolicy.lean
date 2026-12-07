import ProvableZdr.Gate.Contracts.Wire.ReadyPath
import ProvableZdr.Gate.Contracts.Wire.ReadyCreditReply
import ProvableZdr.Gate.Contracts.Wire.ReadyFailure
import ProvableZdr.Gate.Contracts.Wire.FrameError
import ProvableZdr.Gate.Contracts.Wire.FrameBuffer

/-! The pinned AF_VSOCK write (lean-x86) consumes no policy answer, so a reply of
`[.error EACCES]` or `[.error EPERM]` to the measured write is refused. The policy-denial
lemmas `frame_policy_denied` and `ReadyErrorSource.of_policy` that lived here were dropped. -/
