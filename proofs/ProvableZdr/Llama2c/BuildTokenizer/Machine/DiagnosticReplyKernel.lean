import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticKernel
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortMessage
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.DirectGeometry
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfPipeTimers

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Composition

/-- Both the successful write and its error answers retain the task and
physical exit resources, even when the pipe handler wakes epoll readers. -/
theorem DiagnosticKernel.writer {l writer fd id before raw k resumed w written}
    (h : DiagnosticKernel l writer.mem)
    (post : PipeWrite.Post writer fd id l.tid before raw k resumed w written) :
    DiagnosticKernel l written.store := by
  obtain ⟨prior,elapsed,entered⟩ := post.entered
  have atSys := (h.kept (WriteRequest.frame writer)).expired elapsed
  have pending := atSys.phase entered (entered.current.symm.trans post.current)
  have after_ : DiagnosticKernel l k := by
    cases post.effect <;> first | exact pending | exact pending.afterWrite _ _
  exact (after_.phase post.phase (post.effect.memory.1.trans post.current)).kept post.returned.frame

/-- The 12-byte diagnostic returns the kernel resources and reachable timers
at fwrite's physical RET, including all intervening timer expiries. -/
theorem shortReplyKernel {l : Launch} {K : Knows} {L : Lifting image K}
    {c core writer outer before answers out}
    (initial : DiagnosticKernel l c.mem)
    (site : PipeWrite.DirectWriterAt 0x41306a 12 c core writer)
    (reply : PipeWrite.DirectReturned L 0x41306a 12 c writer l.tid l.ports.sink
      (Build.frames 23 0x404505 outer) before answers out) :
    DiagnosticKernel l out.store ∧ ReachableTimersQuiet {before with external:=out.store} l.tid := by
  obtain ⟨_,_,_,_,_,_,_,_,post,_,elapsed⟩ := reply.reply
  exact ⟨((initial.kept site.kept).writer post).expired elapsed,reply.timers⟩

/-- The formatted diagnostic restores the temporary stderr buffer and sticky
error flag after the same writev reply used by the pipe contract. -/
theorem failedOpenReplyKernel {l : Launch} {s : KernelState} {vf writer result}
    (initial : DiagnosticKernel l writer.mem)
    (reply : Vfprintf.PipeTempPost s l.tid vf writer result) :
    DiagnosticKernel l result.store ∧ ReachableTimersQuiet {s with external:=result.store} l.tid := by
  obtain ⟨_,_,_,_,_,_,written,_,_,_,post,returned⟩ := reply.flush
  refine ⟨?_,reply.quiet⟩
  rw [returned]
  exact ((initial.writer post).kept (Vfprintf.unbufferFrame vf written.store)).kept
    (KeptBytes.store (Vfprintf.unbuffer vf written.store) (Vfprintf.stream vf) _)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
