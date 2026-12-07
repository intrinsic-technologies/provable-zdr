import ProvableZdr.Llama2c.Musl.Fn.QsortGates
import ProvableZdr.Llama2c.Img.Evals480

namespace ProvableZdr.Llama2c.Qsort
open X86Proofs SortTree

private theorem orOne {n : Nat} (even : n % 2=0) : n ||| 1 = n+1 := by
  have eq : 2^1*(n/2)=n := by omega
  have set := Nat.two_pow_add_eq_or_of_lt (by decide : 1 < 2^1) (n/2)
  rwa [eq,eq_comm] at set

/-- The low pair is removed by SHLD with immediate 62. Setting the low bit
creates a new root because the next adjacent rank is absent. -/
theorem mergeLow {u earlier mask} (sh : Shape u earlier mask) (pair : mask % 4=3) (room : u.endIdx < 32000) :
    shldResult 62 (0 : BitVec 64) (BitVec.ofNat 64 mask) ||| 1 = BitVec.ofNat 64 (mask/4+1) := by
  obtain ⟨_,_,_,_,_,_,combined⟩ := mergePair sh pair room
  have odd := Nat.mod_two_eq_one_iff_testBit_zero.mpr combined.forest.bits.2.1
  have val : (BitVec.ofNat 64 mask).toNat=mask := Nat.mod_eq_of_lt (by have := maskFits sh; omega)
  have fit : mask/4+1 < 2^64 := by have := maskFits sh; omega
  apply BitVec.eq_of_toNat_eq
  simp only [shldResult,BitVec.toNat_or,show ((0 : BitVec 64) <<< (62 : Nat)).toNat=0 by decide,
    Nat.zero_or,BitVec.toNat_ushiftRight,val,
    Nat.shiftRight_eq_div_pow]
  change mask/4 ||| 1 = (mask/4+1) % 2^64
  rw [Nat.mod_eq_of_lt fit,orOne (by omega)]

/-- A shift by a live release rank never transfers a bit into the high word.
The low word is the new forest mask from singleton insertion. -/
theorem insertWords {u earlier mask} (sh : Shape u earlier mask) {k : Nat} (pos : 0<k) (small : k≤21) :
    (BitVec.ofNat 64 mask >>> (64-k))=0 ∧
    ((BitVec.ofNat 64 mask <<< k) ||| 1)=BitVec.ofNat 64 (2^k*mask+1) := by
  have bound := maskFits sh
  have val : (BitVec.ofNat 64 mask).toNat=mask := Nat.mod_eq_of_lt (by omega)
  have high := Nat.pow_le_pow_right (by decide : 0<2) (show 22 ≤ 64-k by omega)
  have pk := Nat.pow_le_pow_right (by decide : 0<2) small
  have room := Nat.mul_le_mul_left (2^k) (Nat.le_of_lt bound)
  have maxMul := Nat.mul_le_mul_right (2^22) pk
  have fit : 2^k*mask+1<2^64 := by omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,val,Nat.div_eq_of_lt (by omega)]
    rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,val,Nat.shiftLeft_eq,Nat.mul_comm mask]
    change ((2^k*mask) % 2^64 ||| 1) = (2^k*mask+1) % 2^64
    rw [Nat.mod_eq_of_lt (by omega : 2^k*mask<2^64),Nat.mod_eq_of_lt fit]
    have oddBit := Nat.two_pow_add_eq_or_of_lt (b:=1) (Nat.one_lt_two_pow (by omega : k≠0)) mask
    exact oddBit.symm

end ProvableZdr.Llama2c.Qsort
