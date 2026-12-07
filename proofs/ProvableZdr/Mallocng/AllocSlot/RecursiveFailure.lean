import ProvableZdr.Mallocng.AllocSlot.RecycleReturn
import ProvableZdr.Mallocng.AllocSlot.ParentResume

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs word StepsLe ExecWithin Call savedControls)

/-- A negative recursive return clears and recycles the child's issued meta,
returns -1, and keeps the allocations and page charge left by the callee. -/
theorem recursive_failure_return {E H m a} (c : Call) (v : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (code : E.code=image.code) (issued : H.Issued a) (fresh : a∉H.metaAddrs++H.freeAddrs)
    (failed : ((word v 0).setWidth 32).msb=true) (ptr : word v 5=a)
    (classR : Readable m (word v 4+16) 4) (countR : Readable m (word v 4+24) 8) (rd : Readable m (word v 4) 16)
    (align : (word v 4).toNat % 16=0) (spill : memLoad m (word v 4) 128=pairOf a)
    (regions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range) (stk : SlotStack c H)
    (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable) (ctl : savedControls v=savedControls c.args) :
    ∃ o, ExecWithin image 68 (blk 102 Fn.alloc_slot.b102 v m []) o ∧ c.Returns o ∧
      word o.values 0=0xffffffff ∧ o.values[22]=v[22] ∧ o.store=recycleQueue (clearUnused m a) H a ∧
      HeapInv E o.store (freeQueue H a) ∧ (freeQueue H a).allocs=H.allocs ∧
      (freeQueue H a).dataPages=H.dataPages ∧ BytesKept m o.store H.allocs := by
  obtain ⟨u,first,_,_,_,_,k⟩ := b102_resume v m [] _ _ classR countR rfl rfl
  rw [failed] at first
  simp only [↓reduceIte] at first
  obtain ⟨_,rsp,base,_,_,_,_,df,controls⟩ := k
  obtain ⟨o,run,r,result,flags,mem,inv',allocs,pages,kept⟩ := recycle_failure_return true c u inv inj code issued fresh
    (base.trans ptr) (rsp ▸ rd) (rsp ▸ align) (rsp ▸ spill) (rsp ▸ regions) stk saved (rsp.trans sp) ret (controls.trans ctl)
  exact ⟨o,(StepsLe.blockAt (n:=12) func_alloc_slot first (by decide)).exec run,r,result,flags.trans df,mem,inv',allocs,pages,kept⟩

end ProvableZdr.Mallocng.AllocSlot
