import ProvableZdr.Linux.Replies
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c.Musl.Stdio.CallRecord
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

/-- The actual packet completes the indicated call in the release recorder,
with the original argument registers and its signed raw kernel result. -/
def Completed (tid : Tid) (number : Nat) (arg raw : Ptr) (event : KernelState × Decision) : Prop :=
  ∃ answers call, event.2=.reply answers ∧ Ladder.completedSyscall Spec.P event.1 answers=some call ∧
    Spec.Llama2c.TtyCallOk tid event.1 call ∧ call.number=number ∧ call.arguments.arg1=arg ∧ call.result=some raw.toInt

theorem packetRecord {K : Knows} {x z : VM.State image} {tid f site cont s v} {answers : List Answer} {raw : Ptr} {k}
    (p : PendingCall x tid f site cont s v) (q : CurrentQuiet x.machine.external)
    (profile : Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers profileCpu=.ok ⟨.returns raw,k,[]⟩)
    (deflt : Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers {}=.ok ⟨.returns raw,k,[]⟩)
    (step : (linuxUserVM image K).step x (.reply answers)=.next z [])
    : ∃ call, Ladder.completedSyscall Spec.P x.machine answers=some call ∧ call.tid=tid ∧
      call.number=(callNumber v).toNat ∧ call.arguments=callArguments v ∧ call.result=some raw.toInt := by
  obtain ⟨task,e,found,phase,num,args,_⟩ := p.engine
  have filters := (q.task p.current found).filters
  have eq := Linux.engine_reply_complete x.machine tid task e answers ⟨.returns raw,k,[]⟩ p.current found phase filters
    (by rw [num,args]; exact profile)
  have next := eq.symm.trans (step_next step).1
  have witness := Linux.completedSyscall_of x.machine tid task e answers ⟨.returns raw,k,[]⟩ (some raw.toInt)
    p.current found phase filters (by rw [num,args,BitVec.ofNat_toNat]; exact deflt) next (.inl ⟨raw,rfl,rfl⟩)
  rw [num,args] at witness
  exact ⟨_,witness,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.CallRecord
