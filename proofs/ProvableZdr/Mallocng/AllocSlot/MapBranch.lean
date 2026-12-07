import ProvableZdr.Mallocng.AllocSlot.MappedGroupRun
import ProvableZdr.Mallocng.MappingSites

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word savedControls)

/-- The mmap return reloads the byte length from the saved stack word. A
failed call branches to the meta recycling path; any other result is the
returned group base at block 67. -/
theorem b66_mmap_result (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (rd : Readable m (word v 4+16) 8) :
    ∃ w, (blk 66 Fn.alloc_slot.b66 v m s).blockStep image=.next
        (if word v 0=BitVec.allOnes 64 then blk 96 Fn.alloc_slot.b96 w m s else blk 67 Fn.alloc_slot.b67 w m s) ∧
      word w 6=word v 0 ∧ word w 10=memLoad m (word v 4+16) 64 ∧
      ∀ j (hj : j<Reg.count), j≠6 → j≠10 → j≠19 → w[j]=v[j] := by
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b66_eval]
  simp only [word] at rd ⊢
  simp only [rd,↓reduceIte,cmpSpec_ZF,beq_iff_eq]
  by_cases failed : Value.get 64 v[0]=18446744073709551615
  · simp only [show BitVec.allOnes 64=18446744073709551615 by decide,failed,↓reduceIte]
    refine ⟨?_,?jump,?base,?size,?kept⟩
    case jump => alloc_slot_jump
    case base => rfl
    case size => rfl
    case kept => alloc_slot_regs
  · simp only [show BitVec.allOnes 64=18446744073709551615 by decide,failed,↓reduceIte]
    exact ⟨_,by alloc_slot_jump,rfl,rfl,by alloc_slot_regs⟩

end ProvableZdr.Mallocng.AllocSlot
