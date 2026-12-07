import ProvableZdr.Mallocng.AllocSlot.GroupMmapCall
import ProvableZdr.Mallocng.AllocSlot.MapBranch

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word Call CalleeSavedKept savedControls)

/-- Block 66 restores the entire input to the mapped initializer from the
wrapper's callee saves, its nonfailure value, and the saved byte length. -/
theorem mmap_success_resume {v u o m} (s : List (Frame KernelData)) (sc count stride pages : Nat)
    (entry : MmapCallRegs v u) (returns : (⟨u,mmapCallMem v m⟩ : Call).Returns o)
    (ctx : word v 15=ctxAddr) (c12 : word v 12=BitVec.ofNat 64 sc) (c14 : word v 14=BitVec.ofNat 64 sc)
    (divisor : word v 13=BitVec.ofNat 64 stride) (cnt : word v 3=BitVec.ofNat 64 count)
    (size : memLoad o.store (word v 4+16) 64=BitVec.ofNat 64 (4096*pages))
    (readSize : Readable o.store (word v 4+16) 8) (success : word o.values 0≠BitVec.allOnes 64) :
    ∃ w, StepsLe image 8 (blk 66 Fn.alloc_slot.b66 o.values o.store s) (blk 67 Fn.alloc_slot.b67 w o.store s) ∧
      MappedRegs w (word v 5) (word o.values 0) sc count stride pages ∧ word w 4=word v 4 ∧
      w[22]=o.values[22] ∧ savedControls w=savedControls v := by
  have sp := returns.2.1
  change word o.values 4=word u 4+8 at sp
  rw [entry.rsp] at sp
  have rsp : word o.values 4=word v 4 := by rw [sp]; bv_omega
  obtain ⟨w,go,base,length,keeps⟩ := b66_mmap_result o.values o.store s (rsp ▸ readSize)
  rw [ite_eq_right success] at go
  have k (i : Nat) (hi : i<Reg.count := by decide) (n6 : i≠6 := by decide) (n10 : i≠10 := by decide)
      (n19 : i≠19 := by decide) := congrArg (Value.get 64) (keeps i hi n6 n10 n19)
  have e (i : Nat) (hi : i<Reg.count := by decide) (mem : i∈[3,5,12,13,14,15,22,39,53] := by decide) :=
    congrArg (Value.get 64) (entry.kept i hi mem)
  obtain ⟨rbx,rbp,r12,r13,r14,r15,ctl⟩ := returns.2.2
  have control : savedControls w=savedControls o.values := by unfold savedControls;rw [keeps 53,keeps 39] <;> decide
  have ctlU : savedControls u=savedControls v := by unfold savedControls;rw [entry.kept 53,entry.kept 39] <;> decide
  exact ⟨w,StepsLe.blockAt func_alloc_slot go (by decide),
    ⟨(k 15).trans (r15.trans ((e 15).trans ctx)),(k 12).trans (r12.trans ((e 12).trans c12)),
      (k 14).trans (r14.trans ((e 14).trans c14)),(k 5).trans (rbp.trans (e 5)),base,length.trans (rsp ▸ size),
      (k 13).trans (r13.trans ((e 13).trans divisor)),(k 3).trans (rbx.trans ((e 3).trans cnt))⟩,
    (k 4).trans rsp,keeps 22 (by decide) (by decide) (by decide) (by decide),control.trans (ctl.trans ctlU)⟩

end ProvableZdr.Mallocng.AllocSlot
