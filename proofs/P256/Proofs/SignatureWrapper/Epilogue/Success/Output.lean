import P256.Proofs.Program.Output
import P256.Proofs.ReadBe.Input
import P256.Proofs.SecretKeyFromBytes.Model

set_option autoImplicit false

namespace P256.Proofs.SignatureWrapper.Epilogue.Success

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Instructions
open P256.Proofs.SecretKeyFromBytes.Encoding
open Standards.SECG.ECC

theorem bytes_natToOctets {s : RamState} {address : BitVec 64} {value : Nat}
    (allocated : ∀ i < 32, (s.external[address + BitVec.ofNat 64 i]?).isSome)
    (words : ∀ j < 4, memLoad s.external (address + BitVec.ofNat 64 (8*j)) 64 =
      bswap64 (BitVec.ofNat 64 (value / 2^(64*(3-j))))) :
    ∀ i < 32, s.external[address + BitVec.ofNat 64 i]? =
      some (Encoding.natToOctets 32 value).data[i]! := by
  intro i hi
  have hj : i / 8 < 4 := by omega
  have hb := Bytes.of_memLoad (n := 64) (m := s.external)
    (a := address + BitVec.ofNat 64 (8*(i/8))) (by
      intro k hk
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact allocated _ (by omega))
  rw [words (i/8) hj] at hb
  have hbyte := hb (i%8) (by omega)
  have index : 8*(i/8)+i%8 = i := by omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, index] at hbyte
  rw [hbyte]
  congr 1
  rw [storedByte_eq_extract, bswap64_byte _ _ (by omega), ← storedByte_eq_extract,
    P256.Proofs.ReadBe.storedByte_ofNat64 _ _ (by omega)]
  rw [getElem!_pos _ i (by simpa only [ByteArray.size_data, natToOctets_size] using hi),
    natToOctets_getElem _ _ _ hi, Nat.div_div_eq_div_mul]
  have power : 2^(64*(3-i/8))*256^(7-i%8) = 256^(32-1-i) := by
    rw [show (256:Nat)=2^8 by decide +kernel, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  rw [power]

end P256.Proofs.SignatureWrapper.Epilogue.Success
