import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.OpenReady

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Musl.Stdio

private theorem pathByte {k : KernelData} {ptr : BitVec 64} (read : Readable k ptr 8)
    (i : Nat) (inside : i < 8) :
    (Memory.space k).readByte? k.backing .read (ptr.toNat + i) =
      some (UInt8.ofBitVec (memLoad k (ptr + BitVec.ofNat 64 i) 8)) := by
  obtain ⟨m, mapped, perm⟩ := read.2 i inside
  obtain ⟨page, backed⟩ := Memory.backed_of_page_permissions perm
  have allows : m.permissions.allows .read = true := by
    cases kind : m.kind <;> cases state : m.fileState <;>
      simpa [AddressSpace.Mapping.pagePermissions, backed, kind, state, Machine.Platform.access,
        AddressSpace.Permissions.allows, Bool.or_assoc] using perm
  have addr := toNat_add_ofNat read.1 inside
  have small : (ptr + BitVec.ofNat 64 i).toNat < Memory.userLimit := by
    rw [addr]; have := read.1; omega
  have load : memLoad k (ptr + BitVec.ofNat 64 i) 8 = (memByte k (ptr + BitVec.ofNat 64 i)).toBitVec := by
    simp [memLoad]
  rw [load, memByte_kernel _ _ small, addr]
  simp [AddressSpace.readByte?, Memory.byte, Memory.location, AddressSpace.resolve, mapped, backed, allows]

/-- Convert main's three parsed bytes into the exact pathname and copy
    permissions consumed by the kernel open operation. -/
theorem checkpointPathWord {l ds H s} (slot : CheckpointSlot l ds H s)
    (store : Concrete.KernelStore s) :
    OpenLookup.PathWord (Memory.space s.external) s.external.backing (reg s .rdi) false := by
  obtain ⟨read, slash, name, nul, _, low, _⟩ := slot.modelPath
  refine ⟨low, ?_, ?_, ?_, accessiblePrefix_of_accessible _ _ _ .Memory_Read (.inl rfl)
    read.2 read.1 store.allocatedMappings⟩
  · simpa [slash] using pathByte read 0 (by decide)
  · exact (pathByte read 1 (by decide)).trans (congrArg (fun b => some (UInt8.ofBitVec b)) name)
  · exact (pathByte read 2 (by decide)).trans (congrArg (fun b => some (UInt8.ofBitVec b)) nul)

end ProvableZdr.Llama2c.ReadCheckpoint
