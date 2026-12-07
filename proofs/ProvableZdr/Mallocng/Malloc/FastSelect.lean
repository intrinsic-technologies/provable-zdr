import ProvableZdr.Mallocng.Malloc.UnlockSite
import ProvableZdr.Mallocng.AllocSlot.Select
import ProvableZdr.Llama2c.Img.Evals199

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective StepsLe KeptBytes)
open AllocSlot (lowBit_eq slotHash remainingAvail)
set_option maxRecDepth 8192

def FastKeeps (v w : Regs) := ∀ j (hj : j < Reg.count), j≠0 → j≠1 → j≠2 → j≠3 → j≠12 → j≠13 → j≠19 → w[j]=v[j]

theorem b46_fast {g : Meta} (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (ptr : word v 15=g.addr) (f : MetaFacts m g) (nz : g.avail≠0) :
    ∃ u, (blk 46 Fn.__libc_malloc_impl.b46 v m st).blockStep image = .next (blk 47 Fn.__libc_malloc_impl.b47 u m st) ∧
      (word u 0).setWidth 32=g.avail ∧ (word u 1).setWidth 32=BitVec.twoPow 32 g.avail.ctz.toNat ∧ FastKeeps v u := by
  have size := BitVec.ctz_lt_iff_ne_zero.mpr nz
  have flag : ∀ i, i<32 → (andFlags (BitVec.twoPow 32 i)).ZF.getD false=false := by decide +kernel
  unfold word at ptr
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b46_eval]
  simp only [ptr,f.avail.1,f.avail.2,lowBit_eq _ nz,flag _ size,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,?step,?mask,?bit,?kept⟩
  case step => malloc_jump
  case mask =>
    change ((g.avail.setWidth 64).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_eq,setWidth_32]
  case bit =>
    change (((BitVec.twoPow 32 g.avail.ctz.toNat).setWidth 64).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_eq,setWidth_32]
  case kept => alloc_slot_regs

theorem b47_fast {g : Meta} (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (ptr : word v 15=g.addr) (mask : (word v 0).setWidth 32=g.avail)
    (bit : (word v 1).setWidth 32=BitVec.twoPow 32 g.avail.ctz.toNat) (nz : g.avail≠0)
    (wr : Writable image.code m (g.addr+24) 4) (ctr : Readable m (ctxAddr+12) 4)
    (read : Readable (memStore m (g.addr+24) (remainingAvail g)) (debruijnAddr+slotHash g.avail.ctz.toNat) 1)
    (load : memLoad (memStore m (g.addr+24) (remainingAvail g)) (debruijnAddr+slotHash g.avail.ctz.toNat) 8 =
      BitVec.ofNat 8 (debruijn32.getD (slotHash g.avail.ctz.toNat).toNat 0)) :
    ∃ w, (blk 47 Fn.__libc_malloc_impl.b47 v m st).blockStep image = .next
      (blk 48 Fn.__libc_malloc_impl.b48 w (memStore m (g.addr+24) (remainingAvail g)) st) ∧
      word w 13=BitVec.ofNat 64 g.avail.ctz.toNat ∧ word w 12=word w 13 ∧ FastKeeps v w := by
  have rip : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 179+7+
    BitVec.signExtend 64 (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 21)=debruijnAddr := by decide +kernel
  have count : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 180+6+
    BitVec.signExtend 64 (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 22)=ctxAddr+12 := by decide +kernel
  have table : ∀ i, i<32 → (BitVec.ofNat 8 (debruijn32.getD (slotHash i).toNat 0)).signExtend 64=BitVec.ofNat 64 i := by decide +kernel
  unfold word at ptr mask bit
  unfold slotHash remainingAvail at read load
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b47_eval]
  simp only [ptr,mask,bit,rip,count,ctr,wr,read,load,↓reduceIte]
  refine ⟨?_,?step,?idx,?copy,?kept⟩
  case step => malloc_jump
  case idx => exact table _ (BitVec.ctz_lt_iff_ne_zero.mpr nz)
  case copy => rfl
  case kept => alloc_slot_regs

end ProvableZdr.Mallocng.Malloc
