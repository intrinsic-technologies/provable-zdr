import ProvableZdr.Llama2c.Musl.Fn.QsortLocals
import ProvableZdr.Llama2c.Img.Evals484

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- From the shared epilogue, pop the actual spills and return to the original
caller. The two terminal branches both enter this block with the local RSP. -/
theorem epilogue (c : Call) {v m} (sp : word v 4 = (header c).sp)
    (ctrl : savedControls v = savedControls c.args) (fixed : Fixed c m)
    (low : c.ret.toNat < Memory.userLimit) :
    ∃ o, ExecWithin image 8 (block 34 Fn.__qsort_r.b34 v m []) o ∧
      c.Returns o ∧ o.values[22] = v[22] ∧ o.store = m := by
  have addr (k : Nat) (i : Slot) (eq : k+8*i.val=888) :
      word v 4+BitVec.ofNat 64 k = slot c i := by rw [sp]; exact localSlot c k i eq
  have rd (i : Slot) (small : i.val ≤ 6) := (fixed i (Or.inl small)).1
  have val (i : Slot) (small : i.val ≤ 6) := (fixed i (Or.inl small)).2
  have top : word v 4+896 = c.rsp+8 := by rw [sp]; change c.rsp-888+896=_; bv_omega
  have done_ : ∃ o, (block 34 Fn.__qsort_r.b34 v m []).blockStep image = .done o ∧
      c.Returns o ∧ o.values[22]=v[22] ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup, Fn.__qsort_r.b34_eval]
    have a6 : v[4].get 64+840=slot c (6 : Slot) := addr 840 6 (by decide)
    have a5 : v[4].get 64+848=slot c (5 : Slot) := addr 848 5 (by decide)
    have a4 : v[4].get 64+856=slot c (4 : Slot) := addr 856 4 (by decide)
    have a3 : v[4].get 64+864=slot c (3 : Slot) := addr 864 3 (by decide)
    have a2 : v[4].get 64+872=slot c (2 : Slot) := addr 872 2 (by decide)
    have a1 : v[4].get 64+880=slot c (1 : Slot) := addr 880 1 (by decide)
    have a0 : v[4].get 64+888=slot c (0 : Slot) := addr 888 0 (by decide)
    simp only [a6,a5,a4,a3,a2,a1,a0,rd _ (by decide : (6:Slot).val ≤ 6),
      rd _ (by decide : (5:Slot).val ≤ 6),rd _ (by decide : (4:Slot).val ≤ 6),
      rd _ (by decide : (3:Slot).val ≤ 6),rd _ (by decide : (2:Slot).val ≤ 6),
      rd _ (by decide : (1:Slot).val ≤ 6),rd _ (by decide : (0:Slot).val ≤ 6),
      fixed.ret,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,top,val 6 (by decide),val 5 (by decide),val 4 (by decide),
      val 3 (by decide),val 2 (by decide),val 1 (by decide),ctrl⟩,rfl,rfl⟩
  obtain ⟨o,step,ret⟩ := done_
  exact ⟨o,ExecWithin.doneAt lookup step (by decide : (Fn.__qsort_r.counts 34).length ≤ 8),ret⟩

end ProvableZdr.Llama2c.Qsort
