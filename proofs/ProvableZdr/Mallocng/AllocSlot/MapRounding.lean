import ProvableZdr.Mallocng.AllocSlot.Common

namespace ProvableZdr.Mallocng.AllocSlot

/-- mmap block 59 uses a 16-byte group header. Block 61 repeats the same
rounding calculation with 20 bytes for an individual request. Both truncate
the padding to EAX before masking off the low twelve bits. -/
def mapRound (bytes : BitVec 64) (header : Nat) : BitVec 64 :=
  bytes + (((BitVec.ofNat 64 (2^64 - header) - bytes).setWidth 32 &&& 4095).setWidth 64) +
    BitVec.ofNat 64 header

theorem mapRound_eq (bytes header : Nat) (pos : 0 < header) (fit : bytes + header < 2^64) :
    mapRound (BitVec.ofNat 64 bytes) header =
      BitVec.ofNat 64 (4096 * ((bytes + header + 4095) / 4096)) := by
  have small : bytes < 2^64 := by omega
  have high : 2^64 - header < 2^64 := by omega
  have diff :
      (BitVec.ofNat 64 (2^64 - header) - BitVec.ofNat 64 bytes).toNat = 2^64 - header - bytes := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt high]
    omega
  have padding : (((BitVec.ofNat 64 (2^64 - header) - BitVec.ofNat 64 bytes).setWidth 32 &&&
      4095).setWidth 64).toNat = (2^64 - header - bytes) % 4096 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, diff]
    change (((2^64 - header - bytes) % 2^32 &&& (2^12-1)) % 2^64) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [mapRound, BitVec.toNat_add, BitVec.toNat_ofNat, padding]
  omega

theorem groupMapRound (bytes : BitVec 64) :
    bytes + (((18446744073709551600 - bytes).setWidth 32 &&& 4095).setWidth 64) + 16 =
      mapRound bytes 16 := by
  have literal : BitVec.ofNat 64 (2^64 - 16) = (18446744073709551600 : BitVec 64) := by decide
  simp only [mapRound, literal]
  rfl

theorem singleMapRound (bytes : BitVec 64) :
    bytes + (((18446744073709551596 - bytes).setWidth 32 &&& 4095).setWidth 64) + 20 =
      mapRound bytes 20 := by
  have literal : BitVec.ofNat 64 (2^64 - 20) = (18446744073709551596 : BitVec 64) := by decide
  simp only [mapRound, literal]
  rfl

end ProvableZdr.Mallocng.AllocSlot
