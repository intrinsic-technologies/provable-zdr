import ProvableZdr.Mallocng.AllocSlot.ParentEntry
import ProvableZdr.Mallocng.AllZero
import ProvableZdr.Mallocng.AllocSlot.Tables
import ProvableZdr.Llama2c.Img.Evals188

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

/-- The map-length check takes the class-table stride for a nested singleton. -/
theorem b104_parent (v : Regs) (m : KernelData) (fs : List (Frame KernelData)) {g : Meta}
    (ptr : word v 7=g.addr) (f : MetaFacts m g) (zero : g.maplen=0) :
    ∃ w, (blk 104 Fn.alloc_slot.b104 v m fs).blockStep image=.next (blk 110 Fn.alloc_slot.b110 w m fs) ∧
      parentLive w=parentLive v ∧ word w 6=word v 6 ∧ word w 8=word v 8 := by
  unfold word at ptr
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b104_eval]
  simp only [ptr,f.word.1,f.word.2,AllZero.maplen_cmp,← show g.maplen=g.word.toNat/4096 from rfl,zero,
    decide_true,↓reduceIte]
  refine ⟨?_,?jump,?_,?_,?_⟩
  case jump => alloc_slot_jump
  all_goals rfl

/-- Read the size-class bits back from the selected parent and load the stride from rodata. -/
theorem b110_parent {E H m} (v : Regs) (fs : List (Frame KernelData)) {g : Meta}
    (ptr : word v 7=g.addr) (base : word v 8=sizeClassesAddr) (f : MetaFacts m g)
    (mem : HeapMem E m H) (cls : g.sc<48) :
    ∃ w, (blk 110 Fn.alloc_slot.b110 v m fs).blockStep image=.next (blk 111 Fn.alloc_slot.b111 w m fs) ∧
      word w 0=BitVec.ofNat 64 (16*sizeClass g.sc) ∧ parentLive w=parentLive v ∧ word w 6=word v 6 := by
  have rd : Readable m (g.addr+32) 2 := f.word.1.sub (Nat.le_refl _) (by omega)
  have index (k : Nat) : BitVec.ofNat 64 k <<< 1=BitVec.ofNat 64 (2*k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
  obtain ⟨tb,val⟩ := class_load mem g.sc cls
  have bound := GetMeta.sizeClass_le g.sc
  unfold Meta.sc at tb val bound
  unfold word at ptr base
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b110_eval]
  simp only [ptr,rd,f.word16,AllZero.sc_bits2,base,index,tb,val,↓reduceIte]
  refine ⟨?_,?jump,?str,?live,?len⟩
  case jump => alloc_slot_jump
  case str => exact AllZero.cbw_class bound
  case live => rfl
  case len => rfl

end ProvableZdr.Mallocng.AllocSlot
