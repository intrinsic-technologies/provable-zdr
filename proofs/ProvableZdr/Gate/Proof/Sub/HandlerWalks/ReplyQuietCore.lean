import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadQuiet
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Close

/-! # The quiet replies of the post-fork calls

`replyQuiet`: a reply to any of PID 1's post-fork call numbers (`read`, `close`, `fork`, `wait4`,
`kill`, `clock_nanosleep`) is quiet. Kept apart from `PostForkCalls.lean` so that it does not read
the global history induction. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser

abbrev ReplyQuiet := ∀ nr ∈ [0,3,57,61,62,230], ∀ answers, QuietAt nr (.reply answers)
theorem replyQuiet : ReplyQuiet := by
  intro nr mem answers
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact quiet_read_reply _
  · exact quiet_close_reply _
  · exact quiet_fork_reply _
  · exact quiet_wait_reply _
  · exact quiet_kill_reply _
  · exact quiet_sleep_reply _

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
