import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Llama2c.WordScan

/-- The mask of potential zero bytes used by the linked musl string routines. -/
def mark {w} (x addend mask : BitVec w) := (~~~x &&& (x + addend)) &&& mask

private theorem loTest : ∀ x : BitVec 8, mark x 255 128 = 0 ↔ x ≠ 0 := by decide +kernel

private theorem isZero {n} (hi : BitVec n) (lo : BitVec 8) :
    (hi ++ lo) = 0 ↔ hi = 0 ∧ lo = 0 := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_append_eq_mul_add]
  change hi.toNat * 256 + lo.toNat = 0 ↔ hi.toNat = 0 ∧ lo.toNat = 0
  omega

private theorem peel {n} (hi : BitVec n) (lo : BitVec 8) (add mask : BitVec n)
    (carry : lo ≠ 0 → (hi ++ lo) + (add ++ (255 : BitVec 8)) = ((hi + (add+1)) ++ (lo+255))) :
    mark (hi++lo) (add ++ (255 : BitVec 8)) (mask ++ (128 : BitVec 8)) = 0 ↔
      lo ≠ 0 ∧ mark hi (add+1) mask = 0 := by
  by_cases nz : lo = 0
  · subst lo
    constructor
    · intro z
      have low := congrArg (BitVec.setWidth 8) z
      simp only [mark, BitVec.setWidth_and, BitVec.setWidth_not (by omega : 8 ≤ n+8),
        BitVec.setWidth_add _ _ (by omega : 8 ≤ n+8), BitVec.setWidth_append_eq_right] at low
      erw [BitVec.setWidth_zero] at low
      change (128 : BitVec 8) = 0 at low
      contradiction
    · intro h; exact (h.1 rfl).elim
  · unfold mark
    rw [carry nz, BitVec.not_append, BitVec.and_append, BitVec.and_append, isZero]
    exact ⟨fun h => ⟨nz,h.1⟩, fun h => ⟨h.2,(loTest _).mpr nz⟩⟩

private theorem split8 {n} (x : BitVec (n+8)) :
    x = x.extractLsb' 8 n ++ x.setWidth 8 := by
  rw [BitVec.setWidth_eq_extractLsb' (by omega : 8 ≤ n+8)]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8)]
  exact (BitVec.extractLsb'_eq_self ..).symm

private theorem carryNat (a b l m : Nat) (pos : 0 < l) (small : l < 256) :
    (a * 256 + l + (b * 256 + 255)) % (m * 256) =
      ((a + (b + 1)) % m) * 256 + (l + 255) % 256 := by
  have low : (a * 256 + l + (b * 256 + 255)) % 256 = (l + 255) % 256 := by omega
  have high : (a * 256 + l + (b * 256 + 255)) / 256 = a + (b + 1) := by omega
  rw [Nat.mul_comm m 256, Nat.mod_mul, low, high, Nat.mul_comm 256, Nat.add_comm]

private theorem peelWord {n} (x : BitVec (n+8)) (add mask : BitVec n)
    (fit : add.toNat + 1 < 2^n) :
    mark x (add ++ (255 : BitVec 8)) (mask ++ (128 : BitVec 8)) = 0 ↔
      x.setWidth 8 ≠ 0 ∧ mark (x.extractLsb' 8 n) (add+1) mask = 0 := by
  let hi := x.extractLsb' 8 n
  let lo := x.setWidth 8
  have one : (1 : BitVec n).toNat = 1 := by
    change 1 % (2^n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have carry (hn : lo ≠ 0) : (hi ++ lo) + (add ++ (255 : BitVec 8)) = ((hi+(add+1)) ++ (lo+255)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_add, one]
    rw [Nat.mod_eq_of_lt fit, Nat.pow_add]
    have pos : 0 < lo.toNat :=
      Nat.pos_of_ne_zero (fun z => hn (BitVec.eq_of_toNat_eq z))
    exact carryNat hi.toNat add.toNat lo.toNat (2^n) pos lo.isLt
  have h := peel hi lo add mask carry
  change (mark (x.extractLsb' 8 n ++ x.setWidth 8) _ _ = 0 ↔ _) at h
  rwa [← split8 x] at h


private theorem slice {w : Nat} (x : BitVec w) (s n t k : Nat) (bound : t + k ≤ n) :
    (x.extractLsb' s n).extractLsb' t k = x.extractLsb' (s+t) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show t+i < n by omega, Nat.add_assoc]

/-- The word mask is zero exactly when all eight bytes are nonzero. A borrow
from a lower NUL can also mark later nonzero bytes. -/
theorem clear_iff (x : BitVec 64) : mark x 0xfefefefefefefeff 0x8080808080808080 = 0 ↔
    ∀ i < 8, x.extractLsb' (8*i) 8 ≠ 0 := by
  have p0 : mark (x.extractLsb' 0 64) 0xfefefefefefefeff 0x8080808080808080 = 0 ↔
      x.extractLsb' 0 8 ≠ 0 ∧ mark (x.extractLsb' 8 56) 0xfefefefefefeff 0x80808080808080 = 0 := by
    have h := peelWord (n := 56) (x.extractLsb' 0 64) 0xfefefefefefefe 0x80808080808080 (by decide)
    rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64), slice _ _ _ _ _ (by decide), slice _ _ _ _ _ (by decide)] at h
    exact h
  have p1 : mark (x.extractLsb' 8 56) 0xfefefefefefeff 0x80808080808080 = 0 ↔
      x.extractLsb' 8 8 ≠ 0 ∧ mark (x.extractLsb' 16 48) 0xfefefefefeff 0x808080808080 = 0 := by
    have h := peelWord (n := 48) (x.extractLsb' 8 56) 0xfefefefefefe 0x808080808080 (by decide)
    rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 56), slice _ _ _ _ _ (by decide), slice _ _ _ _ _ (by decide)] at h
    exact h
  have p2 : mark (x.extractLsb' 16 48) 0xfefefefefeff 0x808080808080 = 0 ↔
      x.extractLsb' 16 8 ≠ 0 ∧ mark (x.extractLsb' 24 40) 0xfefefefeff 0x8080808080 = 0 := by
    have h := peelWord (n := 40) (x.extractLsb' 16 48) 0xfefefefefe 0x8080808080 (by decide)
    rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 48), slice _ _ _ _ _ (by decide), slice _ _ _ _ _ (by decide)] at h
    exact h
  have p3 : mark (x.extractLsb' 24 40) 0xfefefefeff 0x8080808080 = 0 ↔
      x.extractLsb' 24 8 ≠ 0 ∧ mark (x.extractLsb' 32 32) 0xfefefeff 0x80808080 = 0 := by
    have h := peelWord (n := 32) (x.extractLsb' 24 40) 0xfefefefe 0x80808080 (by decide)
    rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 40), slice _ _ _ _ _ (by decide), slice _ _ _ _ _ (by decide)] at h
    exact h
  have p4 : mark (x.extractLsb' 32 32) 0xfefefeff 0x80808080 = 0 ↔
      x.extractLsb' 32 8 ≠ 0 ∧ mark (x.extractLsb' 40 24) 0xfefeff 0x808080 = 0 := by
    have h := peelWord (n := 24) (x.extractLsb' 32 32) 0xfefefe 0x808080 (by decide)
    rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32), slice _ _ _ _ _ (by decide), slice _ _ _ _ _ (by decide)] at h
    exact h
  have p5 : mark (x.extractLsb' 40 24) 0xfefeff 0x808080 = 0 ↔
      x.extractLsb' 40 8 ≠ 0 ∧ mark (x.extractLsb' 48 16) 0xfeff 0x8080 = 0 := by
    have h := peelWord (n := 16) (x.extractLsb' 40 24) 0xfefe 0x8080 (by decide)
    rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 24), slice _ _ _ _ _ (by decide), slice _ _ _ _ _ (by decide)] at h
    exact h
  have p6 : mark (x.extractLsb' 48 16) 0xfeff 0x8080 = 0 ↔
      x.extractLsb' 48 8 ≠ 0 ∧ mark (x.extractLsb' 56 8) 0xff 0x80 = 0 := by
    have h := peelWord (n := 8) (x.extractLsb' 48 16) 0xfe 0x80 (by decide)
    rw [BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 16), slice _ _ _ _ _ (by decide), slice _ _ _ _ _ (by decide)] at h
    exact h
  rw [BitVec.extractLsb'_eq_self] at p0
  rw [p0, p1, p2, p3, p4, p5, p6, loTest]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩ i hi
    have ix : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases ix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩

/-- Multiplication broadcasts the unsigned search byte to each lane. This is
the exact 64-bit multiply in both memchr and __strchrnul. -/
def broadcast (b : BitVec 8) := (b.setWidth 64) * 0x0101010101010101

set_option maxRecDepth 4096 in
theorem broadcast_byte : ∀ (b : BitVec 8) (i : Fin 8),
    (broadcast b).extractLsb' (8*i.val) 8 = b := by decide +kernel

/-- The linked HASZERO(word XOR broadcast(needle)) test skips the word
precisely when none of its eight bytes is the needle. -/
theorem clear_needle (x : BitVec 64) (b : BitVec 8) :
    mark (x ^^^ broadcast b) 0xfefefefefefefeff 0x8080808080808080 = 0 ↔
      ∀ i < 8, x.extractLsb' (8*i) 8 ≠ b := by
  rw [clear_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [BitVec.extractLsb'_xor, broadcast_byte b ⟨i, hi⟩]
  exact not_congr BitVec.xor_eq_zero_iff

/-- __strchrnul can advance a whole word exactly when both tests succeed. -/
theorem clear_until_nul (x : BitVec 64) (b : BitVec 8) :
    mark x 0xfefefefefefefeff 0x8080808080808080 = 0 ∧
      mark (x ^^^ broadcast b) 0xfefefefefefefeff 0x8080808080808080 = 0 ↔
      ∀ i < 8, x.extractLsb' (8*i) 8 ≠ 0 ∧ x.extractLsb' (8*i) 8 ≠ b := by
  rw [clear_iff, clear_needle]
  exact ⟨fun ⟨nz,ne⟩ i hi => ⟨nz i hi, ne i hi⟩, fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩

end ProvableZdr.Llama2c.WordScan
