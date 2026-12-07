import ProvableZdr.Llama2c.Main.Cleanup.StdinClose
import ProvableZdr.Llama2c.Musl.Stdio.ExitDispatch
import ProvableZdr.Llama2c.Musl.Stdio.SeekSite

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Musl.Stdio Img

private abbrev inputFrames (rs : List (Frame KernelData)) := Musl.Stdio.Exit.frame 6 0x411b3e :: rs

/-- The consumed Llama2c.stdin call returns to the stdout visit with its caller's
callee-saved state and only the saved RBX word changed. -/
theorem consumedToStdout {c inner v m} (live : Musl.Stdio.Exit.Live c v)
    (child : Musl.Stdio.Exit.Child c .input v m Musl.Stdio.stdin inner)
    (wr : Writable code m (Musl.Stdio.Exit.childSlot c) 8)
    (entry : Cleanup.StdinClose.Entry inner) (empty : ExitFile.consumed inner.mem (ExitFile.fp inner))
    (rs : List (Frame KernelData)) :
    ∃ (t : Thread KernelData) (out : CFG.Output Value KernelData Reg.count), Thread.enterFn image "close_file" inner.args inner.mem (inputFrames rs) = some t ∧
      StepsLe image 17 t (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 out.values out.store rs) ∧
      Musl.Stdio.Exit.Live c out.values ∧ inner.Returns out ∧ out.store=ExitFile.pushed inner := by
  obtain ⟨t,out,enter,exec,abi,store⟩ := Cleanup.StdinClose.consumedReturn entry empty
  obtain ⟨reg,_,ret⟩ := child.resume live wr abi rs
  obtain ⟨n,u,bound,path,last⟩ := exec.under (Thread.enterFn_stack_eq enter) (inputFrames rs)
  change Thread.ret image (inputFrames rs) out = .next (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 out.values out.store rs) at ret
  rw [ret] at last
  refine ⟨_,out,?_,⟨n+1,by omega,path.trans (.succ last (.zero _))⟩,reg,abi,store⟩
  rw [Thread.enterFn_stack (stack:=[]) (inputFrames rs),enter]; rfl

/-- A pending Llama2c.stdin seek on the pipe accepts the empty recording and returns
ESPIPE at the actual musl continuation. All extra input is rejected. -/
theorem seekReturns {l : Launch} {x : State image} {regs rs}
    (ag : Agrees instrs.lifting x) (pending : PendingCall x l.tid "__lseek" 1 2 rs regs)
    (frame : PipeFrame l x.machine) (quiet : CurrentQuiet x.machine.external) (noKvm : NoKvm x.machine.external)
    (num : callNumber regs = SYS_lseek) (fd : (callArguments regs).arg1=0) (whence : (callArguments regs).arg3=SEEK_CUR)
    (handler : ¬HandlerAt x.machine.external l.tid 0x410a6f) :
    (∀ as : List Answer, as ≠ [] → (linuxUserVM image instrs.knows).step x (.reply as)=.reject) ∧
      ∃ scope z, ReturnedRegs regs Errno.ESPIPE.result scope ∧
        CallReturns instrs.lifting x [] l.tid "__lseek" 2 rs (Fn.__lseek.b2 place___lseek)
          x.machine.external scope z := by
  have all := Cleanup.stdinSeekDispatch frame pending.current noKvm (callArguments regs) fd whence
  constructor
  · intro as ne
    apply pending.reply_input quiet (err:=.extra)
    rw [num]; exact (all as profileCpu).trans (ite_eq_right ne)
  · apply pending.reply_memory_ok ag quiet num ((all [] profileCpu).trans (ite_eq_left rfl))
      ⟨rfl,rfl,rfl,CodeKept.of_backing rfl⟩ rfl (by decide) Seek.lookup___lseek (by rfl) Seek.resumeAddress handler

/-- After the matching ESPIPE reply, the errno store and return take the
unread branch back to the very same stdout visit as the consumed branch. -/
theorem unreadToStdout {l : Launch} {x z : State image} {c inner v m args regs scope rs}
    (live : Musl.Stdio.Exit.Live c v) (child : Musl.Stdio.Exit.Child c .input v m Musl.Stdio.stdin inner)
    (wr : Writable code m (Musl.Stdio.Exit.childSlot c) 8) (entry : Cleanup.StdinClose.Entry inner)
    (sp : word args 4=inner.rsp) (abi : CalleeSavedKept inner.args args)
    (capture : Keep args regs) (returned_ : ReturnedRegs regs Errno.ESPIPE.result scope)
    (call : CallReturns instrs.lifting x [] l.tid "__lseek" 2 (inputFrames rs)
      (Fn.__lseek.b2 place___lseek) x.machine.external scope z)
    (cur : x.machine.external.current=some l.tid)
    (space : x.machine.external.currentSpace?=(ExitFile.pushed inner).currentSpace?)
    (backing : x.machine.external.backing=(ExitFile.pushed inner).backing)
    (room : Musl.SyscallRetErrorOk code (scope,z.machine.external)) :
    ∃ out : CFG.Output Value KernelData Reg.count, StepsLe image 17 (Seek.callee 2 Fn.__lseek.b2 scope z.machine.external (inputFrames rs))
        (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 out.values out.store rs) ∧ Musl.Stdio.Exit.Live c out.values ∧
      inner.Returns out ∧ word out.values 0 = -1 ∧ KeptBytes z.machine.external out.store (errnoWrites ⟨scope,z.machine.external⟩) ∧
      memLoad out.store (Musl.errnoSlot z.machine.external (word scope 53)) 32=29 := by
  have before := call.store.memory cur
  obtain ⟨out,exec,abi',neg,kept,errno⟩ := Cleanup.StdinClose.unreadReturn entry sp abi capture returned_
    (before.1.trans space) (before.2.trans backing) room
  obtain ⟨ready,_,ret⟩ := child.resume live wr abi' rs
  obtain ⟨n,u,bound,path,last⟩ := exec.under rfl (inputFrames rs)
  change Thread.ret image (inputFrames rs) out = .next (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 out.values out.store rs) at ret
  rw [ret] at last
  exact ⟨out,⟨n+1,by omega,path.trans (.succ last (.zero _))⟩,ready,abi',neg,kept,errno⟩

end ProvableZdr.Llama2c.Main.Exit
