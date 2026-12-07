import ProvableZdr.Spec.Gate.Session

namespace ProvableZdr.Gate
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open Standards.SECG.ECC.Encoding

private theorem be_size (w n : Nat) : (Hpke.be w n).size = w := by
  simp [natToOctets, ByteArray.size]

/-- Lengths are counted in bytes, including the fixed eight-byte header. -/
theorem encoded_size (f : Frame) : f.encode.size = 8 + f.body.size := by
  simp only [Frame.encode, ByteArray.size_append, ByteArray.size_push, be_size]
  rfl

/-- The value recovered by the u32be header load for every representable body length. -/
theorem read_header_length (n : Nat) (hn : n < 2^32) : Hpke.fromBE (Hpke.be 4 n) = n := by
  unfold Hpke.fromBE octetsToNat Hpke.be natToOctets
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_range]
  change 256 * (256 * (256 * (256 * 0 + (UInt8.ofNat (n / 16777216 % 256)).toNat) +
    (UInt8.ofNat (n / 65536 % 256)).toNat) + (UInt8.ofNat (n / 256 % 256)).toNat) +
    (UInt8.ofNat (n / 1 % 256)).toNat = n
  simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod, Nat.div_one, Nat.mul_zero, Nat.zero_add]
  omega

end ProvableZdr.Gate
