import ProvableZdr.Mallocng.Malloc.ClassLookup
import ProvableZdr.Mallocng.Malloc.ClassSearchNumbers

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)
set_option maxRecDepth 12000

private theorem cf6 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 6 = some (Fn.__libc_malloc_impl.b6 place___libc_malloc_impl) := rfl
private theorem cf7 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 7 = some (Fn.__libc_malloc_impl.b7 place___libc_malloc_impl) := rfl
private theorem cf8 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 8 = some (Fn.__libc_malloc_impl.b8 place___libc_malloc_impl) := rfl

/-- The last of the two class table comparisons either accepts the current
class or requests one final increment by moving to block 6. -/
theorem b5_table {E H} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (u : Nat)
    (mem : HeapMem E m H) (lo : 10 ≤ u) (hi : u < 8191) (log : word v 0 = BitVec.ofNat 64 (u+1).log2)
    (sum : word v 1 = BitVec.ofNat 64 (u+1)) (table : word v 6 = sizeClassesAddr) :
    ∃ w, (((blk 5 Fn.__libc_malloc_impl.b5 v m s).blockStep image = .next (blk 8 Fn.__libc_malloc_impl.b8 w m s) ∧
        word w 3 = BitVec.ofNat 64 (AllocSlot.parentClass u) ∧ word w 2 = word w 3) ∨
      ((blk 5 Fn.__libc_malloc_impl.b5 v m s).blockStep image = .next (blk 6 Fn.__libc_malloc_impl.b6 w m s) ∧
        word w 2 = BitVec.ofNat 64 (classTrial u) ∧ AllocSlot.parentClass u = classTrial u+1)) ∧ ClassKeeps v w := by
  obtain ⟨b, t, off₁, off₂, sx, zx, cls⟩ := classIndices u lo hi
  obtain ⟨rd₁,ld₁⟩ := AllocSlot.class_load mem _ b
  obtain ⟨rd₂,ld₂⟩ := AllocSlot.class_load mem _ (Nat.lt_trans t (by decide : 47 < 48))
  rw [← off₁] at rd₁ ld₁
  rw [← off₂] at rd₂ ld₂
  unfold classBaseWord at rd₁ ld₁
  dsimp only [classTrialWord, classBaseWord, classWord] at rd₂ ld₂
  unfold word at log sum table
  have out := Fn.__libc_malloc_impl.b5_eval image.code m place___libc_malloc_impl v
  simp only [log, sum, table, rd₁, ld₁, ↓reduceIte] at out
  cases first : classCarry (classBase u+1) u
  all_goals
    dsimp only [classCarry, classWord] at first
    simp only [first, Bool.false_eq_true, ↓reduceIte] at rd₂ ld₂ out
    simp only [rd₂, ld₂, ↓reduceIte] at out
    dsimp only [classTrialWord, classWord, classBaseWord] at sx zx
    simp only [first, Bool.false_eq_true, ↓reduceIte] at sx zx
    cases last : classCarry (classTrial u) u
    · rw [last] at cls
      dsimp only [classCarry, classWord] at last
      simp only [last, Bool.not_false, ↓reduceIte] at out
      rw [Thread.blockStep_enter func_malloc, out]
      exact ⟨_, .inl ⟨classLocal cf8 _ _ _ _, (BitVec.setWidth_eq _).trans (sx.trans (congrArg (BitVec.ofNat 64) cls.symm)),
        (BitVec.setWidth_eq _).trans (zx.trans ((BitVec.setWidth_eq _).trans sx).symm)⟩, rfl,rfl,rfl,rfl⟩
    · rw [last] at cls
      dsimp only [classCarry, classWord] at last
      simp only [last, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at out
      rw [Thread.blockStep_enter func_malloc, out]
      exact ⟨_, .inr ⟨classLocal cf6 _ _ _ _, (BitVec.setWidth_eq _).trans zx,cls⟩, rfl,rfl,rfl,rfl⟩

theorem b6_increment (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (k : Nat)
    (small : k < 47) (idx : word v 2 = BitVec.ofNat 64 k) :
    ∃ w, (blk 6 Fn.__libc_malloc_impl.b6 v m s).blockStep image = .next (blk 7 Fn.__libc_malloc_impl.b7 w m s) ∧
      word w 2 = BitVec.ofNat 64 (k+1) ∧ ClassKeeps v w := by
  have result := (show ∀ i, i < 47 → (((BitVec.ofNat 64 i).setWidth 32 + 1).setWidth 64) = BitVec.ofNat 64 (i+1) by decide) k small
  unfold word at idx
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b6_eval]
  refine ⟨_,classLocal cf7 _ _ _ _,(BitVec.setWidth_eq _).trans ?_,rfl,rfl,rfl,rfl⟩
  rw [idx]
  exact result

end ProvableZdr.Mallocng.Malloc
