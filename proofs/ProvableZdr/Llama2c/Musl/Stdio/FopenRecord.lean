import ProvableZdr.Llama2c.Musl.Stdio.CallRecord
import ProvableZdr.Llama2c.Musl.Stdio.FopenTrace

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

abbrev Completed := CallRecord.Completed

theorem packetRecord {K : Knows} {x z : VM.State image} {tid f site cont s v} {answers : List Answer} {raw : Ptr} {k}
    (p : PendingCall x tid f site cont s v) (q : CurrentQuiet x.machine.external)
    (profile : Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers profileCpu=.ok ⟨.returns raw,k,[]⟩)
    (deflt : Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers {}=.ok ⟨.returns raw,k,[]⟩)
    (step : (linuxUserVM image K).step x (.reply answers)=.next z [])
    (valid : Recorded tid (callNumber v).toNat (x.machine,.reply answers)) :
    Completed tid (callNumber v).toNat (callArguments v).arg1 raw (x.machine,.reply answers) := by
  obtain ⟨call,seen,_,number,args,result⟩ := CallRecord.packetRecord p q profile deflt step
  exact ⟨answers,call,rfl,seen,(valid _ rfl _ seen).1,number,congrArg RawArguments.arg1 args,result⟩

theorem resumeValue {K : Knows} {L : Lifting image K} {x : VM.State image} {answers tid f cont s body k₁ k₂}
    {v w₁ w₂ : Regs} {z₁ z₂ r₁ r₂}
    (left : CallReturns L x answers tid f cont s body k₁ w₁ z₁) (right : CallReturns L x answers tid f cont s body k₂ w₂ z₂)
    (a : ReturnedRegs v r₁ w₁) (b : ReturnedRegs v r₂ w₂) : r₁=r₂ := by
  cases left.step.symm.trans right.step
  have equal := left.running.thread_eq right.running
  have regs := congrArg (fun th : Thread KernelData => th.cursor.scope.toArray) equal
  have words : w₁=w₂ := Vector.toArray_inj.mp regs
  have regEq := a.1
  rw [words,b.1] at regEq
  exact congrArg (Value.get 64) (regEq.symm)

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
