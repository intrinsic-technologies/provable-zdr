import ProvableZdr.Mallocng.AllocSlot.MappedHeader
import ProvableZdr.Mallocng.AllocSlot.InitValues

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes)

private theorem pageNibble (p : Nat) (old : BitVec 64) :
    (mappedWord p old).setWidth 16 &&& 61440 = BitVec.ofNat 16 (p*4096) := by
  have small : BitVec.ofNat 16 (p*4096)=BitVec.ofNat 16 (p%16*4096) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
  rw [mappedWord,BitVec.setWidth_or,BitVec.setWidth_and,BitVec.and_or_distrib_right,BitVec.and_assoc]
  change (BitVec.ofNat 64 (4096*p)).setWidth 16 &&& 61440 |||
    old.setWidth 16 &&& ((4095:BitVec 16) &&& 61440) = _
  rw [show (4095:BitVec 16) &&& 61440 = (0#16) by decide,BitVec.and_zero,BitVec.or_zero,
    BitVec.setWidth_ofNat_of_le (by decide : 16≤64),Nat.mul_comm 4096 p,small]
  exact (show ∀ i, i<16 → BitVec.ofNat 16 (i*4096) &&& 61440=BitVec.ofNat 16 (i*4096) by decide) (p%16) (Nat.mod_lt _ (by decide))

/-- A full map-length store supplies both the nibble retained by block 71 and
the six high bytes needed for the 64-bit field at publication. For a nested
group, clearing the map length is the same store with zero pages. -/
theorem mappedWord_inputs {m : KernelData} {addr : BitVec 64} {p sc last : Nat} {old : BitVec 64}
    (raw : memLoad m (addr+32) 64=mappedWord p old)
    (cls : sc<64) (idx : last<32) :
    memLoad m (addr+32) 16 &&& 61440=BitVec.ofNat 16 (p*4096) ∧
    memLoad m (addr+34) 48=(groupWord sc last p).extractLsb' 16 48 := by
  let w := memLoad m (addr+32) 64
  have bits (s width : Nat) (bs : s % 8=0) (bw : width % 8=0) (le : s+width≤64) :
      w.extractLsb' s width = memLoad m (addr+32+BitVec.ofNat 64 (s/8)) width :=
    LinuxUserProofs.VM.extractLsb'_memLoad _ _ s width bs bw le
  have lo : w.setWidth 16=memLoad m (addr+32) 16 := by
    rw [BitVec.setWidth_eq_extractLsb' (by decide : 16≤64)]
    simpa using bits 0 16 (by decide) (by decide) (by decide)
  have hi := bits 16 48 (by decide) (by decide) (by decide)
  rw [show addr+32+BitVec.ofNat 64 (16/8)=addr+34 by bv_omega] at hi
  change w=mappedWord p old at raw
  exact ⟨by rw [←lo,raw]; exact pageNibble p _, by rw [←hi,raw]; exact mappedWord_pages _ _ _ _ cls idx⟩

end ProvableZdr.Mallocng.AllocSlot
