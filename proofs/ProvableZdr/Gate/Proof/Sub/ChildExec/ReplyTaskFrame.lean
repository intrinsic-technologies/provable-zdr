import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReply

/-!
# `ReplyTaskFrame`, closed

`replyTaskFrame` takes the exec walk's `ExecReplyFrame`, which `Sub.ExecIsolation.exec_reply_frame`
proves (with `ExeTasks` spelled as its local `ExeKept`).
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyFrames

theorem execReplyFrame : ExecReplyFrame := fun call mi pending nr ran =>
  have ⟨others, kept⟩ := Sub.ExecIsolation.exec_reply_frame call mi pending nr ran
  ⟨others, fun stays => ⟨(kept stays).exe, (kept stays).tasks⟩⟩

/-- `ReplyTaskFrame`, with no remaining hypothesis. -/
theorem replyTaskFrame_closed : ImageParts.ReplyTaskFrame := replyTaskFrame execReplyFrame

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyFrames
