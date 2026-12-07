import ProvableZdr.Llama2c.Musl.Stdio.CallRecord
import ProvableZdr.Llama2c.Musl.Stdio.ClosePacket

namespace ProvableZdr.Llama2c.Musl.Stdio.Close
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

/-- The VM and the release recorder execute the same live-fd close. An
accepted reply records the fd and return value zero and satisfies CallOk. -/
theorem completed {K : Knows} {x z : VM.State image} {tid f site cont s v answers k}
    (p : PendingCall x tid f site cont s v) (q : CurrentQuiet x.machine.external) (nk : NoKvm x.machine.external)
    (num : callNumber v=3) (ok : Spec.Llama2c.ttyArgsOk 3 (callArguments v)=true)
    (out : CloseOutcome x.machine.external (callArguments v) 0 k)
    (step : (linuxUserVM image K).step x (.reply answers)=.next z []) :
    CallRecord.Completed tid 3 (callArguments v).arg1 0 (x.machine,.reply answers) := by
  have cases_ : (∃ err, Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers profileCpu=.error (.input err)) ∨
      ∀ μ, Syscalls.execute x.machine.external (callNumber v) (callArguments v) answers μ=.ok ⟨.returns 0,k,[]⟩ := by
    rw [num]
    have both := Close.packet out nk answers
    cases answers with
    | nil => exact .inl ⟨_,both _⟩
    | cons item rest =>
      cases item <;> first | exact .inl ⟨_,both _⟩ | skip
      rename_i n
      cases n with
      | zero => cases rest with
                | nil => exact .inr both
                | cons a tail => exact .inl ⟨_,both _⟩
      | succ n => exact .inl ⟨_,both _⟩
  rcases cases_ with ⟨err,bad⟩|good
  · have reject := p.reply_input (K:=K) q bad
    rw [step] at reject; contradiction
  · obtain ⟨call,wit,who,number,args,result⟩ := CallRecord.packetRecord p q (good _) (good _) step
    rw [num] at number
    have nr : call.number=3 := number
    refine ⟨answers,call,rfl,wit,⟨who,?_,?_⟩,nr,?_,result⟩
    · rw [args,nr]; exact ok
    · intro eq; rw [nr] at eq; contradiction
    · rw [args]

end ProvableZdr.Llama2c.Musl.Stdio.Close
