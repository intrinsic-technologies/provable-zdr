import ProvableZdr.Llama2c.Main.Exit.StdoutProbe
import ProvableZdr.Llama2c.Musl.Stdio.StdoutVM
import ProvableZdr.Llama2c.Musl.Stdio.StdoutDirection
import ProvableZdr.Llama2c.Musl.Stdio.KernelStep

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls
open LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition Musl.Stdio Img

/-- The pipe ioctl's only accepted answer list resumes the linked stdout
callback with ENOTTY, restores its saved operands and calls the ordinary writer. -/
theorem resumeProbe {l : Launch} {x : State image} {c v rs} (ag : Agrees instrs.lifting x)
    (pending : PendingCall x l.tid "__stdout_write" 2 3 rs v) (args : StdoutWrite.Operands c v)
    (pipe : PipeFrame l x.machine) (noKvm : NoKvm x.machine.external)
    (quiet : CurrentQuiet x.machine.external) (alone : OnlyTask x.machine l.tid)
    (handler : ¬HandlerAt x.machine.external l.tid 0x40f13c)
    (mode : Writable code x.machine.external (word c.args 7+144) 4)
    (spill : Writable code x.machine.external (c.rsp-32) 8) :
    ReplyEvery instrs.knows l.tid x ∧
    (∀ answers, answers ≠ [] → (linuxUserVM image instrs.knows).step x (.reply answers) = .reject) ∧
    ∃ w z inner t, CallReturns instrs.lifting x [] l.tid "__stdout_write" 3 rs (Fn.__stdout_write.b3 place___stdout_write)
        x.machine.external w z ∧ StdoutWrite.Child c Errno.ENOTTY.result z.machine.external inner ∧
      Thread.enterFn image "__stdio_write" inner.args inner.mem (StdoutWrite.frames rs) = some t ∧
      StepsLe image 7 (StdoutWrite.block 3 Fn.__stdout_write.b3 w z.machine.external rs) t ∧
      inner.args[22]=v[22] := by
  have raw := stdoutProbeDispatch pending.current pipe.stdout noKvm (callArguments v) args.fd args.command
  have refused (a : List Answer) (ne : a ≠ []) : (linuxUserVM image instrs.knows).step x (.reply a) = .reject := by
    apply pending.reply_input quiet (err:=.extra)
    rw [args.number,raw,if_neg ne]
  have accepted := raw [] profileCpu
  simp only [ite_true] at accepted
  obtain ⟨w,z,regs,ret⟩ := pending.reply_memory_ok ag quiet args.number accepted
    ⟨rfl,rfl,rfl,CodeKept.of_backing rfl⟩ rfl (by decide) StdoutWrite.lookup (by rfl) StdoutWrite.resumeAddress handler
  have saved := args.toSaved.ofRegisters (w:=w) (by
    intro i listed hi
    have valid : ∀ i∈([3,4,5,8,9,10,12,13,14,15,39,53] : List Nat), i≠0 ∧ i≠1 ∧ i≠11 := by decide
    exact regs.2 i hi (valid i listed).1 (valid i listed).2.1 (valid i listed).2.2)
  have value : word w 0 = Errno.ENOTTY.result := congrArg (Value.get 64) regs.1
  have view := (ret.store.memory pending.current).1
  have same := congrArg (·.getD {}) view
  have newMode : Writable code z.machine.external (word c.args 7+144) 4 :=
    ⟨mode.1,Accessible.of_space' same mode.2.1,fun byte h => Apart.of_space' same (mode.2.2 byte h)⟩
  have newSpill : Writable code z.machine.external (c.rsp-32) 8 :=
    ⟨spill.1,Accessible.of_space' same spill.2.1,fun byte h => Apart.of_space' same (spill.2.2 byte h)⟩
  obtain ⟨inner,t,child,entered,walk,df⟩ := StdoutWrite.handoffDirection saved value newMode newSpill rs
  refine ⟨⟨⟨[],z,ret.step⟩,?_⟩,refused,w,z,inner,t,ret,child,entered,walk,
    df.trans (regs.2 22 (by decide) (by decide) (by decide) (by decide))⟩
  intro a
  cases a with
  | nil => exact .inr ⟨z,_,ret.step,ret.running,ret.onlyTask rfl alone,Nat.le_of_eq ret.store.armedCount,ret.store.processes⟩
  | cons head tail => exact .inl (refused _ (by simp))

end ProvableZdr.Llama2c.Main.Exit
