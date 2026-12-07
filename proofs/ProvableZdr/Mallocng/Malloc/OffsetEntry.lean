import ProvableZdr.Mallocng.Malloc.OffsetRun

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)
set_option maxRecDepth 8192

def EntryKeeps (v w : Regs) : Prop := ∀ i (hi : i<Reg.count), i≠0 → i≠1 → i≠2 → i≠6 → i≠7 → i≠13 → i≠19 → w[i]=v[i]

def rawByte (m : KernelData) (start : BitVec 64) (counter : BitVec 8) : BitVec 8 :=
  if memLoad m (start-3) 8=0 then counter else ((memLoad m (start-2) 16).setWidth 32 + 1).setWidth 8

/-- Compute the slot boundaries and slack, then test the previous header.
The unshifted slot base, end and slack are already in registers on either edge. -/
theorem b56_setup (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (group stride index n : BitVec 64)
    (rd : Readable m (word v 15+16) 8) (back : memLoad m (word v 15+16) 64=group)
    (str : word v 2=stride) (idx : word v 13=index) (req : word v 5=n)
    (read : Readable m (group+index*stride+13) 1) :
    let start := group+index*stride+16
    let delta := stride-n-4
    ∃ w, (blk 56 Fn.__libc_malloc_impl.b56 v m st).blockStep image=.next
      (if memLoad m (start-3) 8=0 then blk 58 Fn.__libc_malloc_impl.b58 w m st else blk 57 Fn.__libc_malloc_impl.b57 w m st) ∧
      word w 0=start ∧ word w 1=delta ∧ word w 2=((word v 3).setWidth 8).setWidth 64 ∧
      word w 6=start+stride-4 ∧ word w 7=delta >>> 4 ∧ EntryKeeps v w := by
  have at3 (x : BitVec 64) : x+16-3=x+13 := by bv_omega
  unfold word at rd back str idx req
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b56_eval]
  simp only [rd,back,str,idx,req,at3,read,cmpSpec_ZF,beq_iff_eq,↓reduceIte]
  split
  all_goals
    refine ⟨?_,?jump,?_,?_,?_,?_,?_,?_⟩
    case jump => malloc_jump
    all_goals first | rfl | alloc_slot_regs

/-- On reuse, read the old 16-bit displacement, add one and truncate to a byte. -/
theorem b57_reuse (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (start : BitVec 64)
    (base : word v 0=start) (rd : Readable m (start-2) 2) :
    ∃ w, (blk 57 Fn.__libc_malloc_impl.b57 v m st).blockStep image=.next (blk 58 Fn.__libc_malloc_impl.b58 w m st) ∧
      word w 2=(((memLoad m (start-2) 16).setWidth 32+1).setWidth 8).setWidth 64 ∧
      (∀ i (hi : i<Reg.count), i≠2 → w[i]=v[i]) := by
  unfold word at base
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b57_eval]
  simp only [base,rd,↓reduceIte]
  refine ⟨?_,?jump,?c,?keep⟩
  case jump => malloc_jump
  case c => rfl
  case keep => alloc_slot_regs

/-- The permanent check byte takes the successful edge on fresh and reused slots. -/
theorem b58_checked (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (start : BitVec 64)
    (base : word v 0=start) (rd : Readable m (start-4) 1) (zero : memLoad m (start-4) 8=0) :
    ∃ w, (blk 58 Fn.__libc_malloc_impl.b58 v m st).blockStep image=.next (blk 60 Fn.__libc_malloc_impl.b60 w m st) ∧
      (∀ i (hi : i<Reg.count), i≠19 → w[i]=v[i]) := by
  unfold word at base
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b58_eval]
  simp only [base,rd,zero,cmpSpec_ZF,beq_self_eq_true,↓reduceIte]
  refine ⟨?_,?jump,?keep⟩
  case jump => malloc_jump
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.Malloc
