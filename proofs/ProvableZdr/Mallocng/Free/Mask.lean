import ProvableZdr.Mallocng.Free.Entry
import ProvableZdr.Mallocng.Free.Model
import ProvableZdr.Mallocng.NtfNested
import ProvableZdr.Llama2c.Img.Evals164
import ProvableZdr.Llama2c.Img.Evals165

/-! Mask assertions, lock elision and the fast freed-mask store. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word savedControls KeptBytes AllInjective)

set_option maxRecDepth 8192

def MaskFrame (v : Regs) := (word v 3, word v 4, word v 5, word v 9, word v 14, word v 15, savedControls v, v[22])

noncomputable abbrev invalidate (m : KernelData) (p : BitVec 64) :=
  memStore (memStore m (p - 3) (255 : BitVec 8)) (p - 2) (0 : BitVec 16)

theorem b14_header (v : Regs) (m : KernelData) (g : Meta) {idx : Nat}
    (gptr : word v 3 = g.addr) (index : word v 1 = BitVec.ofNat 64 idx) (small : idx < 32)
    (facts : MetaFacts m g) (byte : Writable image.code m (word v 9 - 3) 1)
    (short : Writable image.code m (word v 9 - 2) 2) :
    ∃ w, (blk 14 Fn.__libc_free.b14 v m []).blockStep image = .next
        (blk 15 Fn.__libc_free.b15 w (invalidate m (word v 9)) []) ∧
      MaskFrame w = MaskFrame v ∧ word w 6 = (selfMask idx).setWidth 64 ∧ word w 7 = (allMask32 g).setWidth 64 := by
  have rd : Readable m (g.addr + 32) 1 := facts.word.1.sub (Nat.le_refl _) (by omega)
  have wr := short.memStore (word v 9 - 3) (255 : BitVec 8)
  have self : shiftCount 32 ((BitVec.ofNat 64 idx).setWidth 8) = idx := by
    rw [Ntf.shiftCount32]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have last : shiftCount 32 (g.word.setWidth 8) = g.lastIdx := by
    rw [Ntf.shiftCount32]
    unfold Meta.lastIdx
    simp only [BitVec.toNat_setWidth]
    omega
  simp only [word] at gptr index byte wr
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b14_eval]
  simp only [gptr, index, rd, facts.word8, byte, wr, self, last, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl, rfl⟩

theorem mask_disjoint {g : Meta} {s : Slot} (geom : SlotGeom g s) (bound : s.idx < 32) :
    selfMask s.idx &&& (g.avail ||| g.freed) = 0 ∧ g.freed &&& selfMask s.idx = 0 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
    by_cases h : j = s.idx <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_or, Ntf.selfMask_bit bound, h,
      geom.availClear, geom.freedClear]

theorem b15_masks (v : Regs) (m : KernelData) {g : Meta} {s : Slot}
    (gptr : word v 3 = g.addr) (self : word v 6 = (selfMask s.idx).setWidth 64)
    (facts : MetaFacts m g) (geom : SlotGeom g s) (bound : s.idx < 32) :
    ∃ w, (blk 15 Fn.__libc_free.b15 v m []).blockStep image = .next (blk 17 Fn.__libc_free.b17 w m []) ∧
      MaskFrame w = MaskFrame v ∧ word w 0 = (g.avail ||| g.freed).setWidth 64 ∧
      word w 2 = g.freed.setWidth 64 ∧ w[6] = v[6] ∧ w[7] = v[7] := by
  simp only [word] at gptr self
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b15_eval]
  simp only [gptr, self, facts.freed.1, facts.avail.1, facts.freed.2, facts.avail.2,
    setWidth_32, (mask_disjoint geom bound).1, X86Proofs.Refine.testFlags_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem b17_step (v : Regs) (m : KernelData) (g : Meta) (freed : word v 2 = g.freed.setWidth 64) :
    ∃ w, (blk 17 Fn.__libc_free.b17 v m []).blockStep image = .next
      (if g.freed = 0 then blk 29 Fn.__libc_free.b29 w m [] else blk 18 Fn.__libc_free.b18 w m []) ∧
      MaskFrame w = MaskFrame v ∧ w[0] = v[0] ∧ w[2] = v[2] ∧ w[6] = v[6] ∧ w[7] = v[7] := by
  simp only [word] at freed
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b17_eval]
  simp only [freed, setWidth_32, Ntf.test32_zf]
  by_cases z : g.freed = 0
  · simp only [z, decide_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [z, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem b18_step (v : Regs) (m : KernelData) (g : Meta) (idx : Nat)
    (mask : word v 0 = (g.avail ||| g.freed).setWidth 64)
    (self : word v 6 = (selfMask idx).setWidth 64) (all : word v 7 = (allMask32 g).setWidth 64) :
    ∃ w, (blk 18 Fn.__libc_free.b18 v m []).blockStep image = .next
      (if selfMask idx + (g.freed ||| g.avail) = allMask32 g then blk 29 Fn.__libc_free.b29 w m [] else
        blk 19 Fn.__libc_free.b19 w m []) ∧ MaskFrame w = MaskFrame v ∧ w[2] = v[2] ∧ w[6] = v[6] := by
  simp only [word] at mask self all
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b18_eval]
  simp only [mask, self, all, setWidth_32, BitVec.or_comm g.avail g.freed,
    BitVec.add_comm (g.freed ||| g.avail) _, cmpSpec_ZF]
  by_cases full : selfMask idx + (g.freed ||| g.avail) = allMask32 g
  · simp only [full, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨rfl, rfl, rfl⟩
  · simp only [full, beq_eq_false_iff_ne.mpr full, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨rfl, rfl, rfl⟩

theorem b19_unlocked (v : Regs) (m : KernelData) (g : Meta) (s : Slot)
    (self : word v 6 = (selfMask s.idx).setWidth 64) (freed : word v 2 = g.freed.setWidth 64)
    (geom : SlotGeom g s) (bound : s.idx < 32)
    (rd : Readable m needLocksAddr 1) (zero : memLoad m needLocksAddr 8 = 0) :
    ∃ w, (blk 19 Fn.__libc_free.b19 v m []).blockStep image = .next (blk 28 Fn.__libc_free.b28 w m []) ∧
      MaskFrame w = MaskFrame v ∧ word w 1 = (g.freed ||| selfMask s.idx).setWidth 64 := by
  have addr : place___libc_free.pc Fn.__libc_free.code 72 + 7 +
      BitVec.signExtend 64 (place___libc_free.rel32 Fn.__libc_free.code 2) = needLocksAddr := by decide +kernel
  have add := BitVec.add_eq_or_of_and_eq_zero _ _ (mask_disjoint geom bound).2
  simp only [word] at self freed
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b19_eval]
  simp only [addr, rd, zero, self, freed, Ntf.add_64_32, BitVec.add_comm (selfMask s.idx) g.freed, add,
    X86Proofs.Refine.testFlags_ZF, BitVec.and_self, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => free_jump
  exact ⟨rfl, rfl⟩

/-- The fast store is the abstract `orMeta` update; the entry already removed the user slot. -/
theorem b28_store {E H g idx} (v : Regs) (m : KernelData) (ptr : word v 3 = g.addr)
    (mask : word v 1 = (g.freed ||| selfMask idx).setWidth 64) (member : g ∈ H.metas)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code = image.code)
    (idxLe : idx ≤ g.lastIdx) (ac : g.avail.getLsbD idx = false) (fc : g.freed.getLsbD idx = false)
    (transit : ∀ s ∈ H.slots, s.owner = g.addr → s.idx ≠ idx) (nz : g.freed ≠ 0) :
    let m' := memStore m (g.addr + 28) (g.freed ||| selfMask idx)
    ∃ w, (blk 28 Fn.__libc_free.b28 v m []).blockStep image = .next (blk 21 Fn.__libc_free.b21 w m' []) ∧
      MaskFrame w = MaskFrame v ∧ HeapInv E m' (H.updMetas (orMeta g idx)) := by
  dsimp only
  have wr := (Ntf.freed_ok inv.1.layout inv.2.1 member).1
  rw [code] at wr
  simp only [word] at ptr mask
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b28_eval]
  simp only [ptr, mask, setWidth_32, wr, ↓reduceIte]
  have ring : g.addr ∈ H.ringed := Classical.byContradiction fun off => nz (inv.1.offRing g member off).2.1
  refine ⟨?_, ?step, ?_, inv.1.orMeta member idxLe ac fc transit ring ((inv.1.reuseSafe g member).fits (.inr nz)),
    inv.2.1.orMeta inv.1.layout inj member idx, (inv.2.2.of_kept (KeptBytes.store m _ _)).congr rfl rfl rfl rfl⟩
  case step => free_jump
  rfl

end ProvableZdr.Mallocng.Free
