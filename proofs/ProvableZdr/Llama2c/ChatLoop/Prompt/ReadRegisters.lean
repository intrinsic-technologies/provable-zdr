import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadGame

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs

/-- Registers needed at the next count entry, in the coordinates of the
    caller before its fgets instruction. -/
structure ReadRegisters (v w : Regs) : Prop where
  stack : word w 4=word v 4
  position : word w 5=word v 5
  sampler : word w 13=word v 13
  controls : savedControls w=savedControls v

theorem ReadRegisters.ofNull {s v m c o w} (args : ReadArgs s v m c) (abi : c.Returns o)
    (keep : Keep o.values w) : ReadRegisters v w := by
  obtain ⟨_,sp,bp,_,sam,_,_,ctrl⟩ := keep
  obtain ⟨_,rsp,_,rbp,_,r13,_,_,saved⟩ := abi
  exact ⟨(congrArg (Value.get 64) sp).trans (rsp.trans (by rw [args.rsp,BitVec.sub_add_cancel])),
    (congrArg (Value.get 64) bp).trans (rbp.trans (congrArg (Value.get 64) args.bp)),
    (congrArg (Value.get 64) sam).trans (r13.trans (congrArg (Value.get 64) args.r13)),
    ctrl.trans (saved.trans args.controls)⟩

theorem ReadRegisters.ofLine {s v m c o w p body session H files phase}
    (args : ReadArgs s v m c) (abi : c.Returns o) (trim : Trimmed s o p body w session H files phase) :
    ReadRegisters v w := by
  obtain ⟨_,rsp,_,rbp,_,r13,_,_,saved⟩ := abi
  exact ⟨trim.rsp.trans (rsp.trans (by rw [args.rsp,BitVec.sub_add_cancel])),
    trim.regs.bp.trans (rbp.trans (congrArg (Value.get 64) args.bp)),
    trim.regs.r13.trans (r13.trans (congrArg (Value.get 64) args.r13)),
    trim.regs.controls.trans (saved.trans args.controls)⟩

end ProvableZdr.Llama2c.ChatLoop.Guide
