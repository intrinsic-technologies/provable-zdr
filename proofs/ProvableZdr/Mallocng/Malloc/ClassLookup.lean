import ProvableZdr.Mallocng.Malloc.ClassBits

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)
set_option maxRecDepth 8192

theorem classLocal {dst : Nat} {body : Placement → Body KernelData}
    (found : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks dst = some (body place___libc_malloc_impl))
    (pc : Nat) (w : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Thread.transfer image "__libc_malloc_impl" pc s (.jump ⟨.local dst,w,m⟩) = .next (blk dst body w m s) := by
  simp only [Thread.transfer_jump_local,Thread.enter_of_func func_malloc,found,Option.map_some,Thread.Outcome.ofOption_some]

private theorem f3 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 3 = some (Fn.__libc_malloc_impl.b3 place___libc_malloc_impl) := rfl
private theorem f4 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 4 = some (Fn.__libc_malloc_impl.b4 place___libc_malloc_impl) := rfl
private theorem f5 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 5 = some (Fn.__libc_malloc_impl.b5 place___libc_malloc_impl) := rfl

theorem b2_medium (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (n : Nat)
    (arg : word v 7 = BitVec.ofNat 64 n) (lo : 156 < n) (hi : n < 131052) :
    ∃ w, (blk 2 Fn.__libc_malloc_impl.b2 v m s).blockStep image = .next (blk 3 Fn.__libc_malloc_impl.b3 w m s) ∧
      word w 2 = BitVec.ofNat 64 ((n+3)/16) ∧ ClassKeeps v w := by
  have sum : (BitVec.ofNat 64 n + 3).toNat = n+3 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    change (n+3) % (2^64) = n+3
    omega
  have neq : BitVec.ofNat 64 n + 3 ≠ 159 := fun eq => by rw [eq] at sum; change 159=n+3 at sum; omega
  have cmp : (((cmpSpec (BitVec.ofNat 64 n+3) 159).CF || (cmpSpec (BitVec.ofNat 64 n+3) 159).ZF) = false) := by
    simp only [Refine.cmpSpec_CF, cmpSpec_ZF, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨by change ¬_ < 159; rw [sum]; omega, neq⟩
  have units : (BitVec.ofNat 64 n+3) >>> 4 = BitVec.ofNat 64 ((n+3)/16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, sum, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold word at arg
  have out := Fn.__libc_malloc_impl.b2_eval image.code m place___libc_malloc_impl v
  rw [arg, cmp] at out
  simp only [Bool.false_eq_true, ↓reduceIte] at out
  rw [Thread.blockStep_enter func_malloc, out]
  exact ⟨_,classLocal f3 _ _ _ _,(BitVec.setWidth_eq _).trans units,rfl,rfl,rfl,rfl⟩

theorem b3_prefix (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (u : Nat)
    (units : word v 2 = BitVec.ofNat 64 u) :
    ∃ w, (blk 3 Fn.__libc_malloc_impl.b3 v m s).blockStep image = .next (blk 4 Fn.__libc_malloc_impl.b4 w m s) ∧
      (word w 0).setWidth 32 = classPrefix u ∧ (word w 2).setWidth 32 = classPrefix u >>> 4 ∧
      word w 1 = BitVec.ofNat 64 (u+1) ∧ word w 6 = sizeClassesAddr ∧ ClassKeeps v w := by
  have table : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 19 + 7 +
      (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 0).signExtend 64 = sizeClassesAddr := by decide +kernel
  have out := Fn.__libc_malloc_impl.b3_eval image.code m place___libc_malloc_impl v
  unfold word at units
  rw [units,table] at out
  rw [Thread.blockStep_enter func_malloc, out]
  refine ⟨_,classLocal f4 _ _ _ _, ?_, ?_, ?_, BitVec.setWidth_eq _, rfl,rfl,rfl,rfl⟩
  · change (((classPrefix u).setWidth 64).setWidth 64).setWidth 32 = _
    simp only [BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  · change (((classPrefix u >>> 4).setWidth 64).setWidth 64).setWidth 32 = _
    simp only [BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  · exact (BitVec.setWidth_eq _).trans (BitVec.ofNat_add u 1).symm

theorem b4_log {E H} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (u : Nat)
    (mem : HeapMem E m H) (hi : u < 8191) (a : (word v 0).setWidth 32 = classPrefix u)
    (b : (word v 2).setWidth 32 = classPrefix u >>> 4) :
    ∃ w, (blk 4 Fn.__libc_malloc_impl.b4 v m s).blockStep image = .next (blk 5 Fn.__libc_malloc_impl.b5 w m s) ∧
      word w 0 = BitVec.ofNat 64 (u+1).log2 ∧ word w 1 = word v 1 ∧ word w 6 = word v 6 ∧ ClassKeeps v w := by
  have table : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 37 + 7 +
      (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 1).signExtend 64 = debruijnAddr := by decide +kernel
  let i := classHash (classPrefix u) (classPrefix u >>> 4)
  obtain ⟨bound, value⟩ := classHash_value u hi
  obtain ⟨rd,ld⟩ := AllocSlot.debruijn_load mem i.toNat bound
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at rd ld
  unfold word at a b
  have out := Fn.__libc_malloc_impl.b4_eval image.code m place___libc_malloc_impl v
  rw [table,a,b] at out
  change Readable m (debruijnAddr+i) 1 at rd
  dsimp only [i, classHash] at rd ld
  rw [ite_eq_left rd,ld] at out
  rw [Thread.blockStep_enter func_malloc, out]
  exact ⟨_,classLocal f5 _ _ _ _,(BitVec.setWidth_eq _).trans value,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Mallocng.Malloc
