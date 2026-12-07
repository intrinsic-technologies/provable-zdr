import ProvableZdr.Mallocng.Malloc.Entry
import ProvableZdr.Mallocng.Malloc.ClassShape
import ProvableZdr.Llama2c.Img.Evals195
import ProvableZdr.Mallocng.AllocSlot.Prologue

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe savedControls)
set_option maxRecDepth 8192

/-- RSP, the original request, the direction flag and the two saved controls
survive size-class selection and the active-list lookup. -/
def ClassKeeps (v w : Regs) := word w 4=word v 4 ∧ word w 5=word v 5 ∧ w[22]=v[22] ∧ savedControls w=savedControls v

theorem ClassKeeps.trans {v w u : Regs} (a : ClassKeeps v w) (b : ClassKeeps w u) : ClassKeeps v u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩

theorem b2_small (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (n : Nat)
    (arg : word v 7=BitVec.ofNat 64 n) (small : n≤156) :
    ∃ w, (blk 2 Fn.__libc_malloc_impl.b2 v m st).blockStep image = .next (blk 7 Fn.__libc_malloc_impl.b7 w m st) ∧
      word w 2=BitVec.ofNat 64 ((n+3)/16) ∧ ClassKeeps v w := by
  have flag : ∀ n, n<157 → let f := cmpSpec (BitVec.ofNat 64 n+3) 159; (f.CF || f.ZF) = true := by decide +kernel
  have val : ∀ n, n<157 → (BitVec.ofNat 64 n+3) >>> 4=BitVec.ofNat 64 ((n+3)/16) := by decide +kernel
  unfold word at arg
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b2_eval]
  simp only [arg,flag _ (by omega : n<157),↓reduceIte]
  refine ⟨?_,?step,?idx,?keep⟩
  case step => malloc_jump
  case idx => exact val n (by omega)
  case keep => exact ⟨rfl,rfl,rfl,rfl⟩

theorem b7_class (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (sc : Nat) (cls : sc<48)
    (arg : word v 2=BitVec.ofNat 64 sc) :
    ∃ w, (blk 7 Fn.__libc_malloc_impl.b7 v m st).blockStep image = .next (blk 8 Fn.__libc_malloc_impl.b8 w m st) ∧
      word w 3=BitVec.ofNat 64 sc ∧ word w 2 = word v 2 ∧ ClassKeeps v w := by
  unfold word at arg
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b7_eval]
  refine ⟨?_,?step,?idx,?rdx,?keep⟩
  case step => malloc_jump
  case idx => change ((Value.get 64 v[2]).setWidth 32).signExtend 64 = _; rw [arg]; exact (AllocSlot.active_index sc cls).1
  case rdx => rfl
  case keep => exact ⟨rfl,rfl,rfl,rfl⟩

theorem b8_singleThread {E H} (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (mem : HeapMem E m H) :
    ∃ w, (blk 8 Fn.__libc_malloc_impl.b8 v m st).blockStep image = .next (blk 9 Fn.__libc_malloc_impl.b9 w m st) ∧
      word w 14=mallocLockAddr ∧ word w 3=word v 3 ∧ word w 2=word v 2 ∧ ClassKeeps v w := by
  have need : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 54+7+
    BitVec.signExtend 64 (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 2)=needLocksAddr := by decide +kernel
  have lock : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 55+7+
    BitVec.signExtend 64 (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 3)=mallocLockAddr := by decide +kernel
  have ready : Readable m needLocksAddr 1 ∧ memLoad m needLocksAddr 8=0 :=
    mem.fields (⟨needLocksAddr,1,0⟩ : Field) (Ntf.static_mem_fields (List.mem_append_right _ (by simp [globalFields])))
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b8_eval]
  simp only [need,lock,ready.1,ready.2,Refine.testFlags_ZF,BitVec.and_self,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,?step,?lock,?rbx,?rdx,?keep⟩
  case step => malloc_jump
  case lock => rfl
  case rbx => rfl
  case rdx => rfl
  case keep => exact ⟨rfl,rfl,rfl,rfl⟩

theorem b9_head {E H} (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (sc : Nat)
    (mem : HeapMem E m H) (cls : sc<48) (arg : word v 3=BitVec.ofNat 64 sc) :
    ∃ w, (blk 9 Fn.__libc_malloc_impl.b9 v m st).blockStep image = .next
      (if H.active sc=0 then blk 10 Fn.__libc_malloc_impl.b10 w m st else blk 46 Fn.__libc_malloc_impl.b46 w m st) ∧
      word w 15=H.active sc ∧ word w 13=ctxAddr ∧ word w 14=word v 14 ∧ word w 2=word v 2 ∧ word w 3=word v 3 ∧ ClassKeeps v w := by
  have ctx : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 58+7+
    BitVec.signExtend 64 (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 4)=ctxAddr := by decide +kernel
  have index : ∀ k, k<48 → ctxAddr+(BitVec.ofNat 64 k <<< 3)+80=activeAddr k := by decide +kernel
  have h := active_fact mem cls
  unfold word at arg
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b9_eval]
  simp only [ctx,arg,index _ cls,h.1,h.2,Refine.testFlags_ZF,BitVec.and_self,↓reduceIte]
  by_cases zero : H.active sc=0
  all_goals
    have z : (H.active sc == 0) = decide (H.active sc=0) := by rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    simp only [z,zero,beq_self_eq_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?step,?val,?ctx,?lock,?rdx,?rbx,?keep⟩
    case step => malloc_jump
    case val => rfl
    case ctx => rfl
    case lock => rfl
    case rdx => rfl
    case rbx => rfl
    case keep => exact ⟨rfl,rfl,rfl,rfl⟩

end ProvableZdr.Mallocng.Malloc
