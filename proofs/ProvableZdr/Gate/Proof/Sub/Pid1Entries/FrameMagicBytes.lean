import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBytes

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Contracts.Wire

theorem header_magic_high {h : List Edge} {s : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s) {hdr : ByteArray} (size : hdr.size = 8)
    (buffer : bytesAt s headerAt hdr) :
    memLoad s.external 0x44bfaa 8 = BitVec.ofNat 8 (hdr.get! 2).toNat := by
  obtain ⟨a, b, c, d, e, f, g, k, rfl⟩ := eight_bytes hdr size
  exact load8 m active (by decide) (by decide)
    (gateByte_of_bytesAt buffer ⟨2, by change 2 < 8; decide⟩)

theorem header_magic_low {h : List Edge} {s : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s) {hdr : ByteArray} (size : hdr.size = 8)
    (buffer : bytesAt s headerAt hdr) (value : memLoad s.external 0x44bfa8 16 = 0x475a) :
    hdr.get! 0 = 0x5a ∧ hdr.get! 1 = 0x47 := by
  obtain ⟨a, b, c, d, e, f, g, k, rfl⟩ := eight_bytes hdr size
  have a0 := stored_byte m active (u := s) rfl value (j := 0) (by decide) (by decide) (by decide)
  have a1 := stored_byte m active (u := s) rfl value (j := 1) (by decide) (by decide) (by decide)
  have b0 := gateByte_of_bytesAt buffer ⟨0, by change 0 < 8; decide⟩
  have b1 := gateByte_of_bytesAt buffer ⟨1, by change 1 < 8; decide⟩
  exact ⟨Option.some.inj (b0.symm.trans a0), Option.some.inj (b1.symm.trans a1)⟩

theorem unpack_magic {high : BitVec 8} {low : BitVec 16}
    (value : (high.setWidth 32 <<< 16) ||| low.setWidth 32 = 0x31475a) :
    high = 0x31 ∧ low = 0x475a := by
  rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or] at value
  have word := congrArg (BitVec.setWidth 24) value
  have eq : high ++ low = (0x31475a : BitVec 24) := by simpa using word
  exact ⟨BitVec.extractLsb'_append_eq_left.symm.trans (congrArg (BitVec.extractLsb' 16 8) eq),
    BitVec.setWidth_append_eq_right.symm.trans (congrArg (BitVec.setWidth 16) eq)⟩

theorem zero_header_eq {hdr : ByteArray} (size : hdr.size = 8)
    (a : hdr.get! 0 = 0x5a) (b : hdr.get! 1 = 0x47) (c : hdr.get! 2 = 0x31)
    (zero : lenOf hdr = 0) : hdr = (Frame.mk (kindOf hdr) .empty).encode := by
  obtain ⟨a0, a1, a2, tag, d, e, f, g, rfl⟩ := eight_bytes hdr size
  change a0 = 0x5a at a
  change a1 = 0x47 at b
  change a2 = 0x31 at c
  subst a0; subst a1; subst a2
  change Hpke.fromBE ⟨#[d,e,f,g]⟩ = 0 at zero
  rw [fromBE_four] at zero
  have all : d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> change _ = 0 <;> omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := all
  change _ = (ReadPart.body tag 0).lead ++ ByteArray.empty
  rw [ByteArray.append_empty, lead_eq]
  rfl

end ProvableZdr.Gate.Proof.Pid1Entries
