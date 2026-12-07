import ProvableZdr.Gate.CryptoBridge.Entries
import ProvableZdr.Gate.CryptoBridge.AesGcmSites
import ProvableZdr.Gate.CryptoBridge.Observation
import AesGcm.Spec.Program
import X86Proofs.Refine.ReadOnly

namespace ProvableZdr.Gate.CryptoBridge.AesGcm

open _root_.AesGcm.Spec.Program
open X86 X86.Machine X86.UserProcess X86Proofs

private def checkByte (i : Nat) : Bool :=
  i ≥ Extracted.textBytes.size ||
    (release.getD (aesText.fileOffset + i) == Extracted.textBytes.getD i &&
     i + (aesText.lengths.getD i).toNat ≤ Extracted.textBytes.size)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem textChecked : CheckedBlocks checkByte 512 86 := by
  repeat' first | exact True.intro | apply And.intro _ (by decide +kernel)

private theorem checkedByte {i : Nat} (hi : i < Extracted.textBytes.size) :
    release.getD (aesText.fileOffset + i) = Extracted.textBytes.getD i ∧
      i + (aesText.lengths.getD i).toNat ≤ Extracted.textBytes.size := by
  have size : Extracted.textBytes.size = 0xaaaf := rfl
  have small : i < 86 * 512 := by omega
  simpa [checkByte, Nat.not_le_of_gt hi, Bool.and_eq_true] using textChecked.atOffset i small

/-- The RAM witness's ProgramLoaded gives the actual gate instruction bytes at *every*
designated AES site, including the entries reached after each memory cut. -/
theorem loaded_site {r : RamState} (loaded : ProgramLoaded r) {pc bytes}
    (site : aesText.Site pc bytes) : HoldsBytes r.external pc bytes := by
  obtain ⟨i,hi,rfl,_,rfl⟩ := site
  have imageSize : aesText.lengths.size = Extracted.textBytes.size := rfl
  rw [imageSize] at hi
  intro j hj
  have within := (checkedByte hi).2
  have len : j < (aesText.lengths.getD i).toNat := by
    simpa only [Text.bytes, chunked_toListFrom_length] using hj
  have off : i+j < Extracted.textBytes.size := by omega
  let sec : Prelude.ImageSection := ⟨Extracted.textAddress, Extracted.textBytes⟩
  have member : sec ∈ Extracted.programSections := .head _
  have index : i+j < Extracted.textBytes.toList.length := by rwa [chunked_toList_length]
  have inCode := ImageSections.sub_toCodeMap member _
    (mem_codeRange Extracted.textAddress Extracted.textBytes.toList (i+j) index)
  have byte := loaded _ _ inCode
  rw [chunked_getElem_toList] at byte
  have eq := (checkedByte off).1
  have loc : BitVec.ofNat 64 (aesText.base + i + j) = Extracted.textAddress + BitVec.ofNat 64 (i+j) := by
    rw [Nat.add_assoc, BitVec.ofNat_add]; rfl
  rw [loc, byte, ← eq]
  simp [Text.bytes, Prelude.Bytes.Chunked.toListFrom, Nat.add_assoc]

/-- The entire fetch, including the last byte, lies in the linked AES text. -/
theorem site_extent {pc bytes} (site : aesText.Site pc bytes) :
    0x30000000 ≤ pc ∧ pc + bytes.length ≤ 0x3000aaaf := by
  obtain ⟨i, hi, rfl, _, rfl⟩ := site
  have small : i < Extracted.textBytes.size := hi
  have stop := (checkedByte small).2
  change i + _ ≤ 0xaaaf at stop
  rw [Text.bytes, chunked_toListFrom_length]
  change 0x30000000 ≤ 0x30000000 + i ∧ 0x30000000 + i + _ ≤ 0x3000aaaf
  omega

end ProvableZdr.Gate.CryptoBridge.AesGcm
