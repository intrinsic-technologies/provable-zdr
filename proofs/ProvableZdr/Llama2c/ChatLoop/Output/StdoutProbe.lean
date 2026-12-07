import ProvableZdr.Llama2c.Musl.Stdio.StdoutChild
import ProvableZdr.Llama2c.Main.Exit.StdoutProbe
import ProvableZdr.Llama2c.Musl.Stdio.StdoutVM

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls
open LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Spec.Llama2c Img

/-- The first stdout callback resumes on the chat caller's actual frames
    after the pipe rejects the winsize probe with ENOTTY. -/
theorem stdoutProbeReply {K : Knows} {L : Lifting image K} {x : LinuxUserProofs.VM.State image}
    {tid c sink stack v} (agree : Agrees L x)
    (pending : PendingCall x tid "__stdout_write" 2 3 stack v) (args : StdoutWrite.Operands c v)
    (stdout : descriptorFile? x.machine tid 1 = some (pipeFile sink 1))
    (quiet : CurrentQuiet x.machine.external) (plain : NoKvm x.machine.external)
    (handler : ¬HandlerAt x.machine.external tid 0x40f13c) (alone : OnlyTask x.machine tid) :
    ReplyEvery K tid x ∧ ∀ answers, (linuxUserVM image K).step x (.reply answers) = .reject ∨
      ∃ w z, ReturnedRegs v Errno.ENOTTY.result w ∧
        CallReturns L x answers tid "__stdout_write" 3 stack (Fn.__stdout_write.b3 place___stdout_write)
          x.machine.external w z := by
  let R := fun (raw : BitVec 64) (dst : KernelData) => raw = Errno.ENOTTY.result ∧ dst = x.machine.external
  have dispatch := Main.Exit.stdoutProbeDispatch pending.current stdout plain (callArguments v) args.fd args.command
  have each (answers : List Answer) := dispatch answers profileCpu
  have every : ∀ answers, (∃ err, Syscalls.execute x.machine.external 16 (callArguments v) answers profileCpu = .error (.input err)) ∨
      ∃ raw dst, R raw dst ∧ Syscalls.execute x.machine.external 16 (callArguments v) answers profileCpu =
        .ok ⟨.returns raw,dst,[]⟩ := by
    intro answers
    cases answers with
    | nil => exact .inr ⟨_,_,⟨rfl,rfl⟩,by simpa using each []⟩
    | cons a rest => exact .inl ⟨_,by simpa using each (a::rest)⟩
  have memory {raw dst} (h : R raw dst) : dst.current = x.machine.external.current ∧ dst.tasks = x.machine.external.tasks ∧
      dst.spaces = x.machine.external.spaces ∧ CodeKept x.machine.external dst code := by
    obtain ⟨_,rfl⟩ := h; exact ⟨rfl,rfl,rfl,CodeKept.of_backing rfl⟩
  have proc (raw dst) (h : R raw dst) : dst.processes = x.machine.external.processes := h.2 ▸ rfl
  have restart (raw dst) (h : R raw dst) : Errno.restartCode? raw = none := h.1 ▸ (by decide)
  refine ⟨replyEvery_of_memory agree pending alone R quiet args.number every (fun _ _ h => memory h) proc restart
    (fun _ _ h => h.2 ▸ Nat.le_refl _) ⟨[],_,_,⟨rfl,rfl⟩,by simpa using each []⟩
    StdoutWrite.lookup (by rfl) StdoutWrite.resumeAddress handler,?_⟩
  intro answers
  rcases pending.reply_memory_every agree R quiet args.number every (fun _ _ h => memory h) proc restart
    StdoutWrite.lookup (by rfl) StdoutWrite.resumeAddress handler answers with rejected | ⟨_,_,⟨rfl,rfl⟩,w,z,regs,back⟩
  · exact .inl rejected
  · exact .inr ⟨w,z,regs,back⟩

/-- Resume from the ENOTTY reply into the installed ordinary writer on the
    same stack, with r8/r9/r10 and the outer ABI restored from ReturnedRegs. -/
theorem probeToWriter {c v w m} (saved : StdoutWrite.Saved c v)
    (reply : ReturnedRegs v Errno.ENOTTY.result w)
    (mode : Writable code m (word c.args 7+144) 4) (spill : Writable code m (c.rsp-32) 8)
    (stack : List (Frame KernelData)) :
    ∃ inner t, StdoutWrite.Child c Errno.ENOTTY.result m inner ∧
      Thread.enterFn image "__stdio_write" inner.args inner.mem (StdoutWrite.frames stack) = some t ∧
      StepsLe image 7 (StdoutWrite.block 3 Fn.__stdout_write.b3 w m stack) t := by
  have keep := KernelStep.returned_keeps reply
  have live : StdoutWrite.Saved c w := ⟨(congrArg (Value.get 64) (reply.2 8 (by decide) (by decide) (by decide) (by decide))).trans saved.file,
    (congrArg (Value.get 64) (reply.2 9 (by decide) (by decide) (by decide) (by decide))).trans saved.source,
    (congrArg (Value.get 64) (reply.2 10 (by decide) (by decide) (by decide) (by decide))).trans saved.count,
    (congrArg (Value.get 64) keep.2.1).trans saved.stack,saved.abi.trans
      ⟨congrArg (Value.get 64) keep.1,congrArg (Value.get 64) keep.2.2.1,congrArg (Value.get 64) keep.2.2.2.1,
        congrArg (Value.get 64) keep.2.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.2.1,
        congrArg (Value.get 64) keep.2.2.2.2.2.2.1,keep.2.2.2.2.2.2.2⟩⟩
  exact StdoutWrite.handoff live (congrArg (Value.get 64) reply.1) mode spill stack

end ProvableZdr.Llama2c.ChatLoop.Output
