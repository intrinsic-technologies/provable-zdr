import ProvableZdr.Gate.Proof.Crypto.KeyImage
import Hkdf.Proofs.Common.Memory.Pointers
import X86Proofs.Program.ReadWrite.Bytes

namespace ProvableZdr.Gate.CryptoBridge.IndirectCall
open Prelude X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open Proof Proof.Crypto Spec Spec.Gate

/-- The slot lies entirely inside one file-backed, read-only PT_LOAD, and its
eight bytes in the measured release encode the given target little-endian. -/
def readOnlyWord (slot target : BitVec 64) (off : Nat) : Bool :=
  (Elf.segments gateElf).toOption.any (fun segs => segs.headers.any (fun h =>
    h.type == 1 && h.flags == 4 && decide (h.vaddr ≤ slot.toNat ∧
      slot.toNat + 8 ≤ h.vaddr + h.filesz ∧ slot.toNat + 8 ≤ h.vaddr + h.memsz ∧
      off = h.offset + (slot.toNat - h.vaddr)))) &&
  (List.range 8).all (fun j => release.getD (off+j) == storedByte target j)

/-- Both the ELF and the primitive's loaded-image contract identify this
word, independently of the instruction that reads it. -/
structure MeasuredWord (im : CryptoImage) (slot target : BitVec 64) : Prop where
  linked : ∃ off, readOnlyWord slot target off = true
  bounds : 0x3000 ≤ slot.toNat ∧ slot.toNat + 8 ≤ 2^32 ∧ target.toNat < 2^32
  bytes : ∀ w : Wrapper, (operation w).2.image = im → ∀ {r}, KeyImageLoaded w r →
    X86Proofs.Bytes r.external slot 8 (storedByte target)

theorem MeasuredWord.p256 {slot target off}
    (link : readOnlyWord slot target off = true)
    (low : 0x3000 ≤ slot.toNat ∧ slot.toNat + 8 ≤ 2^32 ∧ target.toNat < 2^32)
    (data : ∀ i : Fin 8, P256.Spec.Program.Extracted.programSections.fetchByte (slot + BitVec.ofNat 64 i.val) =
      some (storedByte target i.val)) : MeasuredWord .p256 slot target := by
  refine ⟨⟨off,link⟩,low,?_⟩
  intro w im r loaded i hi
  cases w <;> first | contradiction | exact loaded _ _ (data ⟨i,hi⟩)

theorem MeasuredWord.hkdf {ro : Nat} {target : BitVec 64} {off}
    (link : readOnlyWord (Hkdf.Spec.Program.Extracted.rodataAddress + BitVec.ofNat 64 ro) target off = true)
    (low : 0x3000 ≤ (Hkdf.Spec.Program.Extracted.rodataAddress + BitVec.ofNat 64 ro).toNat ∧
      (Hkdf.Spec.Program.Extracted.rodataAddress + BitVec.ofNat 64 ro).toNat + 8 ≤ 2^32 ∧ target.toNat < 2^32)
    (within : ro+8 ≤ 4968)
    (data : ∀ i : Fin 8, Hkdf.Spec.Program.Extracted.rodataBytes.getD (ro+i.val) = storedByte target i.val) :
    MeasuredWord .hkdf (Hkdf.Spec.Program.Extracted.rodataAddress + BitVec.ofNat 64 ro) target := by
  refine ⟨⟨off,link⟩,low,?_⟩
  intro w im r loaded i hi
  have h : Hkdf.Spec.Program.ProgramLoaded r := by cases w <;> first | contradiction | exact loaded
  have cell := Hkdf.Proofs.Common.Memory.rodata_loaded h (offset := ro+i) (by omega)
  rw [chunked_getElem_toList, data ⟨i,hi⟩] at cell
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using cell

end ProvableZdr.Gate.CryptoBridge.IndirectCall
