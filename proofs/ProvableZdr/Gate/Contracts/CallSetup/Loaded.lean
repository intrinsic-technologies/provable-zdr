import ProvableZdr.Gate.Contracts.CallSetup.Sections
import ProvableZdr.Gate.Contracts.CallSetup.Transport
import ProvableZdr.Gate.Contracts.CallSetup.ImageFrame
import ProvableZdr.Gate.Contracts.CallSetup.Memory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs X86 X86Proofs Prelude

/-- Bytes in each immutable file segment with their exact offsets in the linked ELF. -/
def immutable (ram : Machine.Ram) : Prop :=
  ∀ seg ∈ Qemu.image.loads, seg.permissions.write = false → ∀ off < seg.filesz,
    ram[BitVec.ofNat 64 (seg.vaddr + off)]? = some (Qemu.image.byte (seg.offset + off))

theorem immutable_snapshot {e h space} (p : Push e) (layout : Control.ImageLayout h e.before)
    (vm : e.before.external.space? ⟨0⟩ = some space)
    (writer : LinuxUserProofs.Memory.space e.before.external = space)
    (stack : ∀ i < 8, inSegment (pushAddr e.before + BitVec.ofNat 64 i).toNat ∧
      0x408000 ≤ (pushAddr e.before + BitVec.ofNat 64 i).toNat ∧
      (pushAddr e.before + BitVec.ofNat 64 i).toNat < 0x554728) :
    immutable (snapshot space e.after.external.backing) := by
  intro seg member ro off file
  have bounds : seg.filesz ≤ seg.memsz ∧ 0x3000 ≤ seg.vaddr ∧ seg.vaddr + seg.memsz ≤ 2^32 ∧
      (seg.permissions.write = false → seg.vaddr + seg.filesz ≤ 0x408000 ∨ 0x554728 ≤ seg.vaddr) := by
    simp only [Qemu.image, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst seg <;> decide +kernel
  have within := Nat.lt_of_lt_of_le file bounds.1
  obtain ⟨cur, m, bp, found, _, _, _, _, bytes⟩ := layout.segment member within
  cases Option.some.inj (vm.symm.trans found)
  have low : seg.vaddr + off < 2^32 := by omega
  have natEq : (BitVec.ofNat 64 (seg.vaddr + off)).toNat = seg.vaddr + off :=
    Nat.mod_eq_of_lt (Nat.lt_trans low (by decide))
  rw [snapshot_low _ (by rw [natEq]; exact low) (Or.inr (by rw [natEq]; omega)), natEq]
  refine (p.read _ _ ?_).trans (bytes ro file)
  intro i hi
  obtain ⟨hit, lo, top⟩ := stack i hi
  rw [writer]
  apply image_separate layout vm hit ⟨seg, member, off, within, rfl⟩
  have side := bounds.2.2.2 ro
  omega

theorem section_fetch {ram} (data : immutable ram) (sec : ImageSection) (seg : LoadSegment)
    (member : seg ∈ Qemu.image.loads) (ro : seg.permissions.write = false)
    (base : sec.address.toNat = seg.vaddr) (size : sec.bytes.size ≤ seg.filesz)
    (value : ∀ i < sec.bytes.size, sec.bytes.getD i = Qemu.image.byte (seg.offset+i))
    {a b} (fetch : sec.fetchByte a = some b) : ram[a]? = some b := by
  let i := (a - sec.address).toNat
  change sec.bytes.get? i = some b at fetch
  have hi : i < sec.bytes.size := by
    apply Classical.byContradiction
    intro bad
    simp [Bytes.Chunked.get?, bad] at fetch
  have same : sec.bytes.getD i = b := by simp [Bytes.Chunked.getD, fetch]
  have addr : BitVec.ofNat 64 (seg.vaddr+i) = a := by
    rw [← base, BitVec.ofNat_add, BitVec.ofNat_toNat]
    change sec.address + BitVec.ofNat 64 ((a-sec.address).toNat) = a
    rw [BitVec.ofNat_toNat]
    simp only [BitVec.setWidth_eq]
    exact (BitVec.add_comm _ _).trans (BitVec.sub_add_cancel _ _)
  rw [← addr, data seg member ro i (Nat.lt_of_lt_of_le hi size), ← value i hi, same]

private theorem both {ram : Machine.Ram} {s t : ImageSection}
    (one : ∀ a b, s.fetchByte a = some b → ram[a]? = some b)
    (two : ∀ a b, t.fetchByte a = some b → ram[a]? = some b) :
    ∀ a b, ImageSections.fetchByte [s,t] a = some b → ram[a]? = some b := by
  intro a b h
  cases hs : s.fetchByte a with
  | none => exact two a b (by simpa [ImageSections.fetchByte, hs] using h)
  | some v =>
    obtain rfl : v = b := by simpa [ImageSections.fetchByte, hs] using h
    exact one a v hs

theorem p256_loaded {r : Machine.RamState} (data : immutable r.external) : P256.Spec.Program.Routines.ProgramLoaded r := by
  apply both (s := ⟨P256.Spec.Program.Extracted.textAddress, P256.Spec.Program.Extracted.textBytes⟩)
    (t := ⟨P256.Spec.Program.Extracted.rodataAddress, P256.Spec.Program.Extracted.rodataBytes⟩)
  · apply section_fetch data _ ⟨5, 0x1000, 0x100000, 0x1ce9f, 0x1ce9f, 4096⟩
    · exact List.mem_cons_self
    · rfl
    · rfl
    · decide +kernel
    · exact p256_text
  · apply section_fetch data _ ⟨4, 0x1e000, 0x200000, 0x4598, 0x4598, 4096⟩
    · apply List.mem_cons_of_mem _; exact List.mem_cons_self
    · rfl
    · rfl
    · decide +kernel
    · exact p256_rodata

end ProvableZdr.Gate.Proof.CallSetup
