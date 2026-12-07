import ProvableZdr.Mallocng.Malloc.Enframe
import ProvableZdr.Mallocng.AllZero
import ProvableZdr.Mallocng.NtfRelease
import ProvableZdr.Llama2c.Img.Evals200

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)
set_option maxRecDepth 8192

def StrideKeeps (v w : Regs) : Prop := ∀ j (hj : j<Reg.count), j≠0 → j≠2 → j≠16 → j≠19 → w[j]=v[j]

theorem StrideKeeps.trans {v w u : Regs} (a : StrideKeeps v w) (b : StrideKeeps w u) : StrideKeeps v u :=
  fun j hj h0 h2 cf zf => (b j hj h0 h2 cf zf).trans (a j hj h0 h2 cf zf)

theorem StrideKeeps.word {v w : Regs} (h : StrideKeeps v w) (j : Nat) (hj : j<Reg.count := by decide)
    (h0 : j≠0 := by decide) (h2 : j≠2 := by decide) (cf : j≠16 := by decide) (zf : j≠19 := by decide) :
    word w j hj=word v j hj := congrArg (Value.get 64) (h j hj h0 h2 cf zf)

theorem b49_last (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {g : Meta}
    (ptr : word v 15=g.addr) (f : MetaFacts m g) :
    ∃ w, (blk 49 Fn.__libc_malloc_impl.b49 v m st).blockStep image=.next
      (if g.lastIdx=0 then blk 50 Fn.__libc_malloc_impl.b50 w m st else blk 55 Fn.__libc_malloc_impl.b55 w m st) ∧ StrideKeeps v w := by
  have rd : Readable m (g.addr+32) 1 := f.word.1.sub (Nat.le_refl _) (by omega)
  unfold word at ptr
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b49_eval]
  simp only [ptr,rd,f.word8,AllZero.lastIdx_ne,← show g.lastIdx=g.word.toNat%32 from rfl,↓reduceIte]
  by_cases z : g.lastIdx=0
  all_goals
    simp only [z,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?keep⟩
    case jump => malloc_jump
    case keep => alloc_slot_regs

theorem b50_maplen (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {g : Meta}
    (ptr : word v 15=g.addr) (f : MetaFacts m g) :
    ∃ w, (blk 50 Fn.__libc_malloc_impl.b50 v m st).blockStep image=.next
      (if g.maplen=0 then blk 55 Fn.__libc_malloc_impl.b55 w m st else blk 51 Fn.__libc_malloc_impl.b51 w m st) ∧ StrideKeeps v w := by
  unfold word at ptr
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b50_eval]
  simp only [ptr,f.word.1,f.word.2,AllZero.maplen_cmp,← show g.maplen=g.word.toNat/4096 from rfl,↓reduceIte]
  by_cases z : g.maplen=0
  all_goals
    simp only [z,decide_true,decide_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?keep⟩
    case jump => malloc_jump
    case keep => alloc_slot_regs

theorem b51_mapped (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {g : Meta}
    (ptr : word v 15=g.addr) (f : MetaFacts m g) (last : g.lastIdx=0) (mapped : g.maplen≠0) :
    ∃ w, (blk 51 Fn.__libc_malloc_impl.b51 v m st).blockStep image=.next
      (blk 56 Fn.__libc_malloc_impl.b56 w m st) ∧ word w 2=BitVec.ofNat 64 g.stride ∧ StrideKeeps v w := by
  unfold word at ptr
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b51_eval]
  simp only [ptr,f.word.1,f.word.2,↓reduceIte]
  refine ⟨?_,?jump,?str,?keep⟩
  case jump => malloc_jump
  case str =>
    change (g.word &&& 18446744073709547520)-16=_
    apply BitVec.eq_of_toNat_eq
    rw [Ntf.stride_toNat (wd:=g.word) mapped,Meta.stride,ite_eq_left ⟨last,mapped⟩,BitVec.toNat_ofNat]
    unfold Meta.maplen; have := g.word.isLt; omega
  case keep => alloc_slot_regs

theorem b55_class {E H} (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {g : Meta}
    (ptr : word v 15=g.addr) (f : MetaFacts m g) (mem : HeapMem E m H)
    (cls : g.sc<48) (regular : ¬(g.lastIdx=0 ∧ g.maplen≠0)) :
    ∃ w, (blk 55 Fn.__libc_malloc_impl.b55 v m st).blockStep image=.next
      (blk 56 Fn.__libc_malloc_impl.b56 w m st) ∧ word w 2=BitVec.ofNat 64 g.stride ∧ StrideKeeps v w := by
  have rd : Readable m (g.addr+32) 2 := f.word.1.sub (Nat.le_refl _) (by omega)
  have base : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 205+7+
      BitVec.signExtend 64 (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 25)=sizeClassesAddr := by decide +kernel
  have index (k : Nat) : BitVec.ofNat 64 k <<< 1=BitVec.ofNat 64 (2*k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
  have table : Readable m (sizeClassesAddr+BitVec.ofNat 64 (2*g.sc)) 2 ∧
      memLoad m (sizeClassesAddr+BitVec.ofNat 64 (2*g.sc)) 16=(BitVec.ofNat 64 (sizeClass g.sc)).setWidth 16 :=
    mem.fields _ (HeapState.mem_fields_class (H:=H) cls)
  have read := table.1
  have val := table.2.trans (BitVec.setWidth_ofNat_of_le (by decide : 16≤64) _)
  have size := GetMeta.sizeClass_le g.sc
  unfold Meta.sc at read val size
  unfold word at ptr
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b55_eval]
  simp only [ptr,rd,f.word16,AllZero.sc_bits2,base,index,read,val,↓reduceIte]
  refine ⟨?_,?jump,?str,?keep⟩
  case jump => malloc_jump
  case str =>
    rw [Meta.stride,ite_eq_right regular]
    exact AllZero.cbw_class size
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.Malloc
