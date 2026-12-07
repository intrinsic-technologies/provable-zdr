import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A tail dispatch retains the original return word if it keeps RSP and memory. -/
theorem Keep.tail_returnable {c : Call} {v : Regs} (keep : Keep c.args v)
    (ret : c.Returnable) : (Call.mk v c.mem).Returnable := by
  have rsp : (Call.mk v c.mem).rsp = c.rsp := congrArg (Value.get 64) keep.2.1
  simpa only [Call.Returnable, Call.ret, rsp] using ret

theorem Keep.tail_returns {c : Call} {v : Regs} (keep : Keep c.args v)
    {o : CFG.Output Value KernelData Reg.count} (post : (Call.mk v c.mem).Returns o) :
    c.Returns o := by
  have rsp : (Call.mk v c.mem).rsp = c.rsp := congrArg (Value.get 64) keep.2.1
  obtain ⟨k3, _, k5, k12, k13, k14, k15, ctrl⟩ := keep
  have saved : CalleeSavedKept c.args v :=
    ⟨congrArg (Value.get 64) k3, congrArg (Value.get 64) k5, congrArg (Value.get 64) k12,
     congrArg (Value.get 64) k13, congrArg (Value.get 64) k14, congrArg (Value.get 64) k15, ctrl⟩
  exact ⟨by simpa only [Call.ret, rsp] using post.1,
    post.2.1.trans (congrArg (· + 8) rsp), saved.trans post.2.2⟩

end ProvableZdr.Llama2c
