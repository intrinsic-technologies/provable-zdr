import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
import ProvableZdr.Llama2c.Musl.Stdio.StdoutRequest
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

def withDirection (core : CallsSpec true) (caller : core.Ctx → Call) : CallsSpec true :=
  {core with post := fun a o rs => core.post a o rs ∧ o.values[22]=(caller a).args[22]}

theorem forgetDirection {f core caller lim n} (body : CallsBudgetAt image f (withDirection core caller) lim n) :
    CallsBudgetAt image f core lim n := by
  intro a v m bound pre s
  obtain ⟨t,start,run⟩ := body a v m bound pre s
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  apply Calls.mapEnd (run K L tid cur only α obs acc)
  intro observed u h
  rcases h with ((⟨F,o,rs,found,last,stack,what,post,log⟩|stop)|fault)
  · exact CallsEnd.of_returnThread ⟨F,found,last,stack,what⟩ post.1 log
  · exact .inl (.inr stop)
  · exact .inr fault

namespace WriteRequest

theorem requestDirection (c : Call) {fd} (h : Input c fd) (s : List (Frame KernelData)) :
    ∃ t w regs, Thread.enterFn image "__stdio_write" c.args c.mem s=some t ∧
      StepsLe image 30 t (block 11 Fn.__stdio_write.b11 w (prepared c) s) ∧
      (block 11 Fn.__stdio_write.b11 w (prepared c) s).blockStep image=.kernel regs (prepared c) (.block "__stdio_write" 11 12 s) ∧
      Request c fd (iovAddr c) (iovCount c) (buffered c+count c) regs ∧ regs[22]=c.args[22] := by
  obtain ⟨t,w,regs,start,path,sys,req⟩ := request c h []
  have keep := Direction.steps path (Direction.startFn (s:=[]) (by decide) trivial start)
  have extended := Direction.prefixUnder path s
  rw [Thread.enterFn_stack_eq start] at extended
  refine ⟨_,w,regs,?_,extended,?_,req,?_⟩
  · rw [Thread.enterFn_stack (stack:=[]) s,start]; rfl
  · rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b11_eval,Thread.transfer_call_sys] at sys ⊢
    cases sys; rfl
  · rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b11_eval,Thread.transfer_call_sys] at sys
    cases sys; exact keep.2.2.choose_spec.1

end WriteRequest

namespace StdoutWrite

theorem requestDirection (c : Call) (rep : FileRep c.mem (word c.args 7) .stdout) (access : FileAccess c.mem (word c.args 7))
    (s : List (Frame KernelData)) :
    ∃ t w regs, Thread.enterFn image "__stdout_write" c.args c.mem s=some t ∧
      StepsLe image 12 t (block 2 Fn.__stdout_write.b2 w (installed c) s) ∧
      (block 2 Fn.__stdout_write.b2 w (installed c) s).blockStep image=.kernel regs (installed c) (.block "__stdout_write" 2 3 s) ∧
      Saved c regs ∧ callNumber regs=16 ∧ (callArguments regs).arg1=1 ∧ (callArguments regs).arg2=0x5413 ∧
      (callArguments regs).arg3=c.rsp-16 ∧ regs[22]=c.args[22] := by
  obtain ⟨t,w,regs,start,path,sys,saved,nr,fd,cmd,buf,_⟩ := request c rep access []
  have keep := Direction.steps path (Direction.startFn (s:=[]) (by decide) trivial start)
  have extended := Direction.prefixUnder path s
  rw [Thread.enterFn_stack_eq start] at extended
  refine ⟨_,w,regs,?_,extended,?_,saved,nr,fd,cmd,buf,?_⟩
  · rw [Thread.enterFn_stack (stack:=[]) s,start]; rfl
  · rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b2_eval,Thread.transfer_call_sys] at sys ⊢
    cases sys; rfl
  · rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b2_eval,Thread.transfer_call_sys] at sys
    cases sys; exact keep.2.2.choose_spec.1

end StdoutWrite
end ProvableZdr.Llama2c.Musl.Stdio
