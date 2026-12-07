import ProvableZdr.Mallocng.AllocSlot.InitStores
import ProvableZdr.Llama2c.Img.Evals183

/-! Publishing the active-index byte and packed meta word and taking new slot zero. -/
namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective NumDisjoint KeptBytes)

def takeNewStore (m : KernelData) (g : Meta) : KernelData :=
  memStore (memStore (memStore m (g.group + 8) g.activeByte) (g.addr + 32) (g.word.setWidth 16))
    (g.addr + 24) (g.avail - 1)

theorem takeNewStore_kept (m : KernelData) (g : Meta) : KeptBytes m (takeNewStore m g)
    [(g.group + 8,1), (g.addr + 32,2), (g.addr + 24,4)] :=
  ((KeptBytes.store m (g.group + 8) g.activeByte).trans
    (KeptBytes.store _ (g.addr + 32) (g.word.setWidth 16))).trans (KeptBytes.store _ (g.addr + 24) (g.avail - 1))

private theorem pack16 (flags : BitVec 32) (old : BitVec 16) :
    (flags ||| (mergeGPR 16 (old &&& 61440) (old.setWidth 64)).setWidth 32).setWidth 16 =
      flags.setWidth 16 ||| (old &&& 61440) := by
  have shr : (old.setWidth 64).toNat >>> 16 = 0 := by
    rw [Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth]
    have := old.isLt
    omega
  simp only [mergeGPR, show (16 : Nat) ≠ 32 by decide, ↓reduceIte, X86.Runtime.setSlice,
    show (16 : Nat) ≠ 0 by decide, Nat.zero_add, Nat.pow_zero, Nat.mod_one, Nat.shiftLeft_zero,
    shr, Nat.zero_shiftLeft, Nat.zero_or]
  have cast (v : BitVec 16) : BitVec.ofNat 64 v.toNat = v.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [cast]
  simp

/-- Block 71 takes slot zero and proves the null-next assertion before queueing.
The two bitfield merges retain the original high active bits and the low page-count nibble. -/
theorem b71_init (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (a : InitArea m g) (inj : AllInjective m) (ptr : word v 5 = g.addr) (base : word v 1 = g.group)
    (available : memLoad m (g.addr + 24) 32 = g.avail) (unlinked : memLoad m (g.addr + 8) 64 = 0)
    (active : ((word v 0).setWidth 32 ||| (word v 2).setWidth 32 &&& 4294967264).setWidth 8 = g.activeByte)
    (packed : (word v 3).setWidth 16 ||| (memLoad m (g.addr + 32) 16 &&& 61440) = g.word.setWidth 16) :
    ∃ w, (blk 71 Fn.alloc_slot.b71 v m s).blockStep image = .next (blk 73 Fn.alloc_slot.b73 w (takeNewStore m g) s) ∧
      InitKeeps v w := by
  let m₁ := memStore m (g.group + 8) g.activeByte
  let m₂ := memStore m₁ (g.addr + 32) (g.word.setWidth 16)
  have k₁ := KeptBytes.store m (g.group + 8) g.activeByte
  have k₂ := k₁.trans (KeptBytes.store m₁ (g.addr + 32) (g.word.setWidth 16))
  have low := a.metaR.1
  have groupLow := a.groupR.1
  have apart := a.separate
  unfold NumDisjoint at apart; dsimp only at apart
  have num (off : Nat) (ok : off ≤ 40) :
      (g.addr + BitVec.ofNat 64 off).toNat = g.addr.toNat + off := toNat_add_small (by unfold Memory.userLimit at low; omega)
  have group8 : (g.group + 8).toNat = g.group.toNat + 8 := toNat_add_small (c := 8) (by unfold Memory.userLimit at groupLow; omega)
  have off8 : (g.addr + 8).toNat = g.addr.toNat + 8 := num 8 (by decide)
  have off24 : (g.addr + 24).toNat = g.addr.toNat + 24 := num 24 (by decide)
  have off32 : (g.addr + 32).toNat = g.addr.toNat + 32 := num 32 (by decide)
  have w8 : Writable image.code m (g.group + 8) 1 := (a.groupRW 8 1 (by decide)).2
  have r16 : Readable m₁ (g.addr + 32) 2 := k₁.readable (a.metaRW 32 2 (by decide)).1
  have r24 : Readable m₁ (g.addr + 24) 4 := k₁.readable (a.metaRW 24 4 (by decide)).1
  have w16 : Writable image.code m₁ (g.addr + 32) 2 := k₁.writable (a.metaRW 32 2 (by decide)).2
  have rNext : Readable m₂ (g.addr + 8) 8 := k₂.readable (a.metaRW 8 8 (by decide)).1
  have w24 : Writable image.code m₂ (g.addr + 24) 4 := k₂.writable (a.metaRW 24 4 (by decide)).2
  have read16 : memLoad m₁ (g.addr + 32) 16 = memLoad m (g.addr + 32) 16 := by
    apply k₁.load_disj inj r16.1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    simp only [NumDisjoint]; omega
  have read24 : memLoad m₁ (g.addr + 24) 32 = g.avail := by
    refine (k₁.load_disj inj r24.1 ?_).trans available
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    simp only [NumDisjoint]; omega
  have next : memLoad m₂ (g.addr + 8) 64 = 0 := by
    refine (k₂.load_disj inj rNext.1 ?_).trans unlinked
    intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp only [NumDisjoint] <;> omega
  have word16 : ((word v 3).setWidth 32 |||
      (mergeGPR 16 (memLoad m₁ (g.addr + 32) 16 &&& 61440)
        ((memLoad m₁ (g.addr + 32) 16).setWidth 64)).setWidth 32).setWidth 16 = g.word.setWidth 16 := by
    rw [pack16, read16]; simpa using packed
  simp only [word] at ptr base active word16
  dsimp only [m₁, m₂] at read24 next w24 rNext r16 r24 w16 word16
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b71_eval]
  simp only [ptr, base, active, w8, r16, r24, w16, read24, word16, w24, rNext, next, cmpSpec_ZF,
    beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?jump, ?kept⟩
  case jump => alloc_slot_jump
  case kept => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
