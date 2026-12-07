import ProvableZdr.Gate.Contracts.Cleanup.ScrubLayout
import LinuxUserProofs.VM.LoadChunks

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Loader Control X86Proofs
open Prelude.Bytes

private theorem release_text : Chunked.SameFrom Img.textSection.bytes gateElf 0x23000 = true := by
  decide +kernel

theorem gate_text_byte {x : BitVec 64 × UInt8} (inside : x ∈ Img.code) :
    ∃ i < 0x698f, x.1.toNat = 0x400000 + i ∧ Qemu.image.byte (0x23000 + i) = x.2 := by
  have textMem : x ∈ Img.textSection.toCodeMap := by
    simpa [Img.code,Img.sections,Prelude.ImageSections.toCodeMap] using inside
  obtain ⟨i,rfl⟩ := (mem_codeRange_iff _ _ _).mp textMem
  have short : i.val < Img.textSection.bytes.size := chunked_toList_length _ ▸ i.isLt
  have size : Img.textSection.bytes.size = 0x698f := by decide +kernel
  have low : i.val < 0x698f := size ▸ short
  refine ⟨i.val,low,?_,?_⟩
  · change ((0x400000 : BitVec 64) + BitVec.ofNat 64 i.val).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i.val) (by omega)]
    change (0x400000 + i.val) % (2^64) = _
    exact Nat.mod_eq_of_lt (by omega)
  · rw [VM.byte_of_readExecutable Qemu.read_image _ (show 0x23000 + i.val < 359504 by omega)]
    change UInt8.ofNat (gateElf.readLE (0x23000 + i.val) 1) = _
    rw [← Chunked.getD_of_sameFrom release_text short, chunked_getElem_toList]

/-- An endpoint with this release's image layout can fetch every byte in
the lifted gate, even after an instruction has written to private memory. -/
theorem gate_code_in_image {h s} (layout : ImageLayout h s) :
    VM.CodeInSpace Img.image s.external ⟨0⟩ := by
  obtain ⟨_,_,_,space,_,vm,_⟩ := layout.source
  refine ⟨space,vm,?_⟩
  intro x member
  obtain ⟨i,small,addr,byte⟩ := gate_text_byte member
  let seg : LoadSegment := ⟨5,0x23000,0x400000,0x698f,0x698f,4096⟩
  have present : seg ∈ Qemu.image.loads :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨sp,m,p,lookup,atAddr,back,perm,_,read⟩ := layout.segment present (show i < seg.memsz from small)
  cases Option.some.inj (lookup.symm.trans vm)
  have lit := read (by decide) small
  change space.mappingAt? (0x400000+i) = some m at atAddr
  have exec : m.permissions.execute = true := by rw [perm]; decide
  have canRead : m.permissions.allows .read = true := by rw [perm]; decide
  refine ⟨?_,m,addr ▸ atAddr,?_,?_⟩
  · rw [addr]
    change 0x400000 + i < 2^47
    omega
  · unfold AddressSpace.Mapping.pagePermissions
    rw [back]
    cases m.kind <;> cases m.fileState <;> exact exec
  · change space.readByte? s.external.backing .read (0x400000+i) = some (Qemu.image.byte (0x23000+i)) at lit
    simp only [AddressSpace.readByte?,AddressSpace.resolve,atAddr,back,canRead,Option.map_some,
      ↓reduceIte,bind,Option.bind] at lit
    rw [addr]
    simpa [LinuxUserProofs.Memory.byte,LinuxUserProofs.Memory.location,AddressSpace.resolve,atAddr,back]
      using (Option.some.inj lit).trans byte

end ProvableZdr.Gate.Proof.Cleanup
