import ProvableZdr.Mallocng.ScratchDepth.Interior.Instruction
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Program.Entry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

private theorem section_byte {ss : Prelude.ImageSections} {s : Prelude.ImageSection} (present : s ∈ ss)
    (a : BitVec 64) (lo : s.address.toNat ≤ a.toNat) (hi : a.toNat < s.address.toNat + s.bytes.size) :
    ∃ b, (a,b) ∈ ss.toCodeMap := by
  let i := a.toNat - s.address.toNat
  have inRange : i < s.bytes.toList.length := by rw [chunked_toList_length]; dsimp [i]; omega
  have addr : s.address + BitVec.ofNat 64 i = a := by
    apply BitVec.eq_of_toNat_eq
    have low : i < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) a.isLt
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt low,
      show s.address.toNat + i = a.toNat by dsimp [i]; omega,Nat.mod_eq_of_lt a.isLt]
  refine ⟨s.bytes.toList[i],List.mem_flatMap.mpr ⟨s,present,?_⟩⟩
  have cell := mem_codeRange s.address s.bytes.toList i inRange
  rw [addr] at cell
  exact cell

/-- Every address in a chosen prefix of the linked text section is protected by
    the linked code map. -/
theorem text_floor_covered (width : Nat) (fit : 0x401000 + width ≤ 0x412056)
    (a : BitVec 64) (lo : 0x401000 ≤ a.toNat)
    (hi : a.toNat < 0x401000 + width) : ∃ b, (a,b) ∈ code := by
  apply section_byte (ss := sections) (s := load1Section) (.head _) a
  · have address : load1Section.address.toNat = 0x401000 := by decide
    rwa [address]
  · have address : load1Section.address.toNat = 0x401000 := by decide
    have endpoint : load1Section.address.toNat + load1Section.bytes.size = 0x412056 := by decide
    rw [address] at endpoint
    omega

/-- No completed CALL whose saved continuation lies in a chosen protected
    text prefix can cross into or below that prefix. -/
theorem call_stays_above_text {base width : Nat} {k : KernelData} {saved : BitVec 64}
    (fit : 0x401000 + width ≤ 0x412056)
    (above : 0x401000 + width ≤ base) (short : base ≤ saved.toNat + width)
    (write : Writable code k saved 8) : 0x401000 + width ≤ saved.toNat :=
  callee_floor above short (text_floor_covered width fit) write

end ProvableZdr.Mallocng.ScratchDepth.Interior
