import ProvableZdr.Mallocng.AllocSlot.InitRun

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs

private theorem packLow16 {sc idx pages : Nat} (cls : sc < 64) (last : idx < 32) :
    (groupWord sc idx pages).setWidth 16 = BitVec.ofNat 16 idx ||| 32 ||| (BitVec.ofNat 16 sc <<< 6) |||
      BitVec.ofNat 16 (pages * 4096) := by
  have reduce (a : Nat) : BitVec.ofNat 16 (pages*4096+a) = BitVec.ofNat 16 (pages%16*4096+a) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  rw [groupWord, BitVec.setWidth_ofNat_of_le (by decide : 16 ≤ 64)]
  simp only [Nat.add_assoc]
  rw [reduce, show BitVec.ofNat 16 (pages * 4096) = BitVec.ofNat 16 (pages%16*4096) by simpa using reduce 0]
  have check : ∀ h, h < 16 → ∀ c, c < 64 → ∀ i, i < 32 →
      BitVec.ofNat 16 (h*4096 + (c*64 + (32+i))) =
        BitVec.ofNat 16 i ||| 32 ||| (BitVec.ofNat 16 c <<< 6) ||| BitVec.ofNat 16 (h*4096) := by
    set_option maxRecDepth 65536 in decide +kernel
  exact check _ (Nat.mod_lt _ (by decide)) _ cls _ last

private theorem packByte (old : BitVec 8) (idx : Nat) (small : idx < 32) :
    BitVec.ofNat 8 (32 * (old.toNat / 32) + idx) = BitVec.ofNat 8 idx ||| old &&& 224 := by
  revert old idx
  set_option maxRecDepth 8192 in decide +kernel

/-- The raw page-count nibble comes from the earlier mapped or nested branch.
The other upper bits of the group byte may have any value. -/
theorem newGroup_initValues (m : KernelData) (addr base : BitVec 64) {sc last active pages : Nat}
    (cls : sc < 48) (idx : last < 32) (act : active ≤ last) (bounded : pages < 2^52)
    (next : memLoad m (addr+8) 64 = 0)
    (pageBits : memLoad m (addr+32) 16 &&& 61440 = BitVec.ofNat 16 (pages*4096)) :
    InitValues m (newGroup addr base sc last active pages (memLoad m (base+8) 8)) := by
  let old := memLoad m (base+8) 8
  obtain ⟨c, l, a, _, _⟩ := newGroup_fields addr base old (by omega : sc < 64) idx act bounded
  change InitValues m (newGroup addr base sc last active pages old)
  constructor
  · exact next
  · rw [a]; rfl
  · rw [l]; change ((2 : BitVec 32) <<< last - 1) - ((2 : BitVec 32) <<< active - 1) = ((2 : BitVec 32) <<< last - ((2 : BitVec 32) <<< active - 1)) - 1
    generalize ((2 : BitVec 32) <<< last) = x
    generalize ((2 : BitVec 32) <<< active - 1) = y
    bv_omega
  · rw [a]; exact packByte old _ (by omega)
  · rw [l,c]; change (groupWord sc last pages).setWidth 16 = _ ||| (memLoad m (addr+32) 16 &&& 61440)
    rw [pageBits]; exact packLow16 (by omega) idx

/-- Taking index zero preserves all new-group masks, including full activation
of class zero. The first user slot has both mask bits clear. -/
theorem newGroup_takeZero {g : Meta} (ok : g.MasksOk)
    (initial : g.avail = (2 : BitVec 32) <<< g.activeIdx - 1) :
    let t := { g with avail := g.avail - 1 }
    t.MasksOk ∧ t.avail.getLsbD 0 = false ∧ t.freed.getLsbD 0 = false := by
  have finiteBits : ∀ i : Nat, i < 32 →
      let x := (2 : BitVec 32) <<< i - 1
      (x - 1) &&& x = x - 1 ∧ x.getLsbD 0 = true ∧ (x-1).getLsbD 0 = false := by decide
  have bits := finiteBits g.activeIdx (Nat.mod_lt _ (by decide))
  rw [← initial] at bits
  have sub := congrArg BitVec.toNat bits.1
  simp only [BitVec.toNat_and] at sub
  have fits (b : Nat) (h : g.avail.toNat &&& b = g.avail.toNat) :
      (g.avail-1).toNat &&& b = (g.avail-1).toNat := by
    calc _ = ((g.avail-1).toNat &&& g.avail.toNat) &&& b := by rw [sub]
         _ = _ := by rw [Nat.and_assoc, h, sub]
  have disj : (g.avail-1) &&& g.freed = 0 := by
    calc _ = ((g.avail-1) &&& g.avail) &&& g.freed := by rw [bits.1]
         _ = 0 := by rw [BitVec.and_assoc, ok.disjoint]; simp
  have free0 := congrArg (fun v : BitVec 32 => v.getLsbD 0) ok.disjoint
  simp only [BitVec.getLsbD_and, bits.2.1, Bool.true_and] at free0
  exact ⟨⟨disj, fits _ ok.availIn, ok.freedIn, fits _ ok.availActive, ok.inactiveFreed,
    ok.activeLe, ok.classZeroFull⟩, bits.2.2, free0⟩

/-- A new singleton consumes its only available bit at publication. Its
freed mask is already empty. Larger groups use the ordinary class stride. -/
theorem reuseSafe_afterZero {g : Meta} (masks : g.MasksOk) (initial : g.avail = (2 : BitVec 32) <<< g.activeIdx - 1) :
    ({g with avail := g.avail - 1} : Meta).ReuseSafe := by
  intro short
  change g.stride < 16 * sizeClass g.sc at short
  by_cases singleton : g.lastIdx = 0 ∧ g.maplen ≠ 0
  · have active : g.activeIdx = 0 := Nat.eq_zero_of_le_zero (singleton.1 ▸ masks.activeLe)
    have avail : g.avail = 1 := by rw [initial, active]; decide
    have bound : g.allMask = 1 := by simp [Meta.allMask, singleton.1]
    have allowed := masks.freedIn
    rw [bound] at allowed
    have upper : g.freed.toNat < 2 := by
      rw [← allowed]
      change g.freed.toNat &&& (2 ^ 1 - 1) < 2 ^ 1
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have zero : g.freed = 0 := by
      apply Classical.byContradiction
      intro nonzero
      have pos : g.freed.toNat ≠ 0 := fun eq => nonzero (BitVec.eq_of_toNat_eq eq)
      have one : g.freed = 1 := BitVec.eq_of_toNat_eq (show g.freed.toNat = 1 by omega)
      have disjoint := masks.disjoint
      rw [avail, one] at disjoint
      contradiction
    exact ⟨by change g.avail - 1 = 0; rw [avail]; rfl, zero⟩
  · rw [Meta.stride, ite_eq_right singleton] at short
    omega


end ProvableZdr.Mallocng.AllocSlot
