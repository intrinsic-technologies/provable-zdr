import Hkdf.Proofs.Common.Memory.Pointers
import Hkdf.Proofs.Key.Hash.Initialize.Payload

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.InitialWords

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def ivWords : List (BitVec 64) :=
  [0xbb67ae856a09e667,0xa54ff53a3c6ef372,0x9b05688c510e527f,0x5be0cd191f83d9ab]

theorem iv_loaded {s : RamState} (loaded : ProgramLoaded s) :
    ∀ j < 4, MemReadable s (0x21000ee0 + BitVec.ofNat 64 (8*j)) 8 ∧
      memLoad s.external (0x21000ee0 + BitVec.ofNat 64 (8*j)) 64 = ivWords[j]! := by
  intro j hj
  have bytes : ∀ i : Fin 8,
      Extracted.rodataBytes.toList[3808 + 8*j + i.val]'(by
        rw [chunked_toList_length, rodataBytes_size]; omega) =
          storedByte (ivWords[j]!) i.val := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    all_goals decide +kernel +revert
  have stored : Bytes s.external (0x21000ee0 + BitVec.ofNat 64 (8*j)) 8
      (storedByte (ivWords[j]!)) := by
    intro i hi
    have byte := Hkdf.Proofs.Common.Memory.rodata_loaded loaded
      (offset := 3808 + 8*j + i) (by omega)
    rw [bytes ⟨i, hi⟩] at byte
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, Extracted.rodataAddress,
      BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using byte
  have bound : (0x21000ee0 + BitVec.ofNat 64 (8*j) : BitVec 64).toNat + 8 < 2^32 := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    all_goals decide
  exact ⟨stored.readable (Nat.le_of_lt bound), stored.memLoad (by decide) (by decide)⟩

theorem inner_rodata_program {j k : Nat} (hj : j < 4) (hk : k < 8) :
    InProgram (0x21000ee0 + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k) := by
  have offset : 3808 + 8*j + k < Extracted.rodataBytes.toList.length := by
    rw [chunked_toList_length, rodataBytes_size]
    omega
  have address : (0x21000ee0 + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k : BitVec 64) =
      Extracted.rodataAddress + BitVec.ofNat 64 (3808 + 8*j + k) := by
    simp only [Extracted.rodataAddress, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  rw [address]
  refine ⟨Extracted.rodataBytes.toList[3808+8*j+k], ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨Extracted.rodataAddress, Extracted.rodataBytes⟩,
    by simp [Extracted.programSections], ?_⟩
  exact (mem_codeRange_iff _ _ _).mpr ⟨⟨3808+8*j+k, offset⟩, rfl⟩

theorem hash_and_count_of_words {t : RamState} {address : BitVec 64}
    (readable : MemReadable t address 40)
    (w0 : memLoad t.external address 64 = 0xbb67ae856a09e667)
    (w1 : memLoad t.external (address + 8) 64 = 0xa54ff53a3c6ef372)
    (w2 : memLoad t.external (address + 16) 64 = 0x9b05688c510e527f)
    (w3 : memLoad t.external (address + 24) 64 = 0x5be0cd191f83d9ab)
    (count : memLoad t.external (address + 32) 64 = 1) :
    HashStateAt t address initialHash ∧ loadBytes t.external (address + 32) 8 = .ok 1 := by
  refine ⟨Hkdf.Proofs.Key.Hash.Initialize.hashStateAt_initialHash_of_packedWords
    ⟨by have low := readable.low; omega, fun i hi => readable.mem i (by omega)⟩ ?_, ?_⟩
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getElem!_cons_zero] using w0
    · exact w1
    · exact w2
    · exact w3
  · have bytes := Bytes.of_memLoad (n := 64) (m := t.external) (a := address + 32) (by
      intro i hi
      change (t.external[address + BitVec.ofNat 64 32 + BitVec.ofNat 64 i]?).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readable.mem (32+i) (by omega))
    rw [count] at bytes
    exact bytes.loadBytes64

end Hkdf.Proofs.Common.SHA256.InitialWords
