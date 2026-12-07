import ProvableZdr.Llama2c.Musl.Stdio.StdoutChild
import ProvableZdr.Llama2c.Musl.Stdio.WriterDirection

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem handoffDirection {c v m raw} (saved : Saved c v) (value : word v 0=raw)
    (mode : Writable code m (word c.args 7+144) 4) (spill : Writable code m (c.rsp-32) 8)
    (s : List (Frame KernelData)) :
    ∃ inner t, Child c raw m inner ∧ Thread.enterFn image "__stdio_write" inner.args inner.mem (frames s)=some t ∧
      StepsLe image 7 (block 3 Fn.__stdout_write.b3 v m s) t ∧ inner.args[22]=v[22] := by
  obtain ⟨inner,t,child,start,path⟩ := handoff saved value mode spill []
  have entry : Thread.enter image "__stdout_write" 3 v m []=some (block 3 Fn.__stdout_write.b3 v m []) := by rw [Thread.enter_of_func lookup]; rfl
  have base : Direction.Start v[22] (block 3 Fn.__stdout_write.b3 v m []) := ⟨"__stdout_write",3,v,m,[],by decide,trivial,rfl,entry⟩
  have flag := Direction.enterFnDF start (Direction.steps path base.running)
  have extended := Direction.prefixUnder path s
  rw [Thread.enterFn_stack_eq start] at extended
  refine ⟨inner,_,child,?_,extended,flag⟩
  rw [Thread.enterFn_stack (stack:=frames []) (frames s),start]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
