import ProvableZdr.Gate.Proof.Invariant

/-! The reply deadline in the session block, read by the release sleep.

`gate_main` copies the 16 bytes at `0x4510b0` (`SESSION+0x3070`: seconds at `0x4510b0`, nanoseconds
at `0x4510b8`) to `[rsp+0x10]` at `0x400f2f`–`0x400f42` and passes `rsp+0x10` to
`clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, …)` at `0x400f56`. The words are stored by the
launch arm of `gate_phase` at `0x403a81`/`0x403a88` from the clock sample.

`ReplyDeadlineBytes` says that at the copy they encode the session's reply
deadline. Only the release-wake edge itself needs it (`release_sleep_quiet`'s `requested`); the
phase at the write (`0x400f76`) follows from monitor validity without it. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser

/-- Explicit premise: at the release copy `0x400f2f` the 16 bytes at `0x4510b0` encode the reply
deadline of the session that waits to reply. -/
def ReplyDeadlineBytes : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400f2f →
    siteAt h s = .reply → ∀ {k i r f}, (monAt installed h).session.phase = .waitingToReply k i r f →
    timespec s 0x4510b0 = some r

end ProvableZdr.Gate.Proof.Sub.SealSite
