import ProvableZdr.Llama2c.Main.Cleanup.StdinPipe
import ProvableZdr.Llama2c.Musl.Stdio.Seek

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls Img Spec.Llama2c Composition Musl.Stdio

/-- The entry registers of stdin's FILE callback determine the actual syscall
packet. Its only successful dispatch returns ESPIPE and leaves the kernel intact. -/
theorem stdinCallback {l : Launch} {s : KernelState} {v : Regs}
    (frames : List (Frame KernelData)) (pipes : PipeFrame l s)
    (current : s.external.current = some l.tid) (noKvm : NoKvm s.external)
    (read : Readable s.external (word v 7 + 120) 4)
    (fd : memLoad s.external (word v 7 + 120) 32 = 0) (mode : word v 2 = 1) :
    ∃ t x args, Thread.enterFn image "__stdio_seek" v s.external frames = some t ∧
      StepsLe image 5 t (Seek.callee 1 Fn.__lseek.b1 x s.external frames) ∧
      (Seek.callee 1 Fn.__lseek.b1 x s.external frames).blockStep image =
        .kernel args s.external (.block "__lseek" 1 2 frames) ∧
      callNumber args = SYS_lseek ∧ (callArguments args).arg1 = 0 ∧
      (callArguments args).arg2 = word v 6 ∧ (callArguments args).arg3 = SEEK_CUR ∧
      argsOk (callNumber args).toNat (callArguments args) = true ∧
      (∀ answers cpu, Syscalls.execute s.external (callNumber args) (callArguments args) answers cpu =
        if answers = [] then .ok ⟨.returns Errno.ESPIPE.result, s.external, []⟩
        else .error (.input .extra)) ∧ Keep v args ∧ args[22] = v[22] := by
  obtain ⟨t,x,a,ent,path,step,num,first,off,third,keep,df⟩ := Seek.requestRaw v s.external frames read
  have zero : (callArguments a).arg1 = 0 := by rw [first, fd] <;> rfl
  have cur : (callArguments a).arg3 = SEEK_CUR := by rw [third, mode] <;> rfl
  refine ⟨t,x,a,ent,path,step,num,zero,off,cur,?_,?_,keep,df⟩
  · rw [num]
    exact stdinSeekAllowed _ zero cur
  · intro answers cpu
    rw [num]
    exact stdinSeekDispatch pipes current noKvm _ zero cur answers cpu

/-- Resuming the linked __lseek after the pipe reply sets errno to ESPIPE
and returns -1 through musl's __syscall_ret. -/
theorem stdinCallbackReturn (c : Call) (ret : c.Returnable)
    (value : word c.args 0 = Errno.ESPIPE.result)
    (room : Musl.SyscallRetErrorOk image.code (c.args,c.mem)) :
    ∃ o, ExecWithin image 16 (Seek.callee 2 Fn.__lseek.b2 c.args c.mem []) o ∧
      c.Returns o ∧ word o.values 0 = -1 ∧ KeptBytes c.mem o.store (errnoWrites c) ∧
      memLoad o.store (Musl.errnoSlot c.mem (word c.args 53)) 32 = 29 := by
  have bad : Musl.ErrorResult (word c.args 0) := by rw [value]; decide
  obtain ⟨o,path,returns,raw,kept,err,_⟩ := Seek.reply c ret (fun _ => room)
  refine ⟨o,path,returns,?_,kept,?_⟩
  · simpa only [ite_eq_left bad] using raw
  · rw [err bad, value]
    decide

end ProvableZdr.Llama2c.Main.Cleanup
