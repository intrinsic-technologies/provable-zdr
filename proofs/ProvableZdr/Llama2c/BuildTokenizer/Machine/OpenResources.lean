import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenLookup
import ProvableZdr.Llama2c.BuildTokenizer.Machine.Slot
import ProvableZdr.Llama2c.Game.Carry

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Composition Musl.Stdio

private theorem pathByte {k : KernelData} {ptr : BitVec 64} (read : Readable k ptr 8)
    (i : Nat) (inside : i < 8) :
    (Memory.space k).readByte? k.backing .read (ptr.toNat + i) =
      some (UInt8.ofBitVec (memLoad k (ptr + BitVec.ofNat 64 i) 8)) := by
  obtain ⟨mp, mapping, access⟩ := read.2 i inside
  obtain ⟨page, backed⟩ := Memory.backed_of_page_permissions access
  have permit : mp.permissions.allows .read = true := by
    cases kind : mp.kind <;> cases state : mp.fileState <;>
      simpa [AddressSpace.Mapping.pagePermissions, backed, kind, state, Machine.Platform.access,
        AddressSpace.Permissions.allows, Bool.or_assoc] using access
  have addr := toNat_add_ofNat read.1 inside
  have small : (ptr + BitVec.ofNat 64 i).toNat < Memory.userLimit := by
    rw [addr]; have := read.1; omega
  simp [memLoad, memByte_kernel _ _ small, addr, AddressSpace.readByte?, Memory.byte,
    Memory.location, AddressSpace.resolve, mapping, backed, permit]

theorem TokenizerSlot.pathWord {l H s} (slot : TokenizerSlot l H s) (store : Concrete.KernelStore s)
    (pathHigh : (reg s .rsi).toNat + 8 ≤ AddressSpace.userAddressLimit) :
    OpenLookup.PathWord (Memory.space s.external) s.external.backing (reg s .rsi) true := by
  obtain ⟨read, slash, name, nul, _, _⟩ := slot.path
  refine ⟨pathHigh, ?_, ?_, ?_, accessiblePrefix_of_accessible _ _ _ .Memory_Read (.inl rfl)
    read.2 read.1 store.allocatedMappings⟩
  · simpa [slash] using pathByte read 0 (by decide)
  · exact (pathByte read 1 (by decide)).trans (congrArg (fun b => some (UInt8.ofBitVec b)) name)
  · exact (pathByte read 2 (by decide)).trans (congrArg (fun b => some (UInt8.ofBitVec b)) nul)

/-- The three standard pipe descriptors and the raw model descriptor occupy 0 through 3. -/
theorem TokenizerSlot.fdAvailable {l H s} (slot : TokenizerSlot l H s)
    (kernel : Concrete.KernelFacts l s) (pipes : PipeFrame l s)
    (current : s.external.current = some l.tid) : OpenLookup.Available s.external 4 := by
  intro table selected
  obtain ⟨t, same, free, _⟩ := slot.freeFd
  obtain rfl := Option.some.inj (same.symm.trans selected)
  obtain ⟨_, _, task, _⟩ := kernel.staged
  have tableAt := same
  simp only [KernelData.currentFileTable?, KernelData.currentTask?, current, Option.bind_some,
    task.found] at tableAt
  have present {i file} (found : descriptorFile? s l.tid i = some file) :
      (t.descriptors.get? i).isSome = true := by
    cases entry : t.descriptors.get? i with
    | none =>
      change t.descriptors[i]? = none at entry
      simp [descriptorFile?, task.found, tableAt, entry] at found
    | some _ => rfl
  refine ⟨free, ?_⟩
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact present pipes.stdin
  · exact present pipes.stdout
  · exact present pipes.stderr
  · obtain ⟨other, entry, _, desc, atThree, _⟩ := slot.modelFd
    cases desc.symm.trans same
    rw [atThree]; rfl

/-- The physical /t argument, the task's recorded limits and the first free descriptor at entry. -/
theorem TokenizerSlot.openKernelRoom {l H s} (slot : TokenizerSlot l H s)
    (kernel : Concrete.KernelFacts l s) (pipes : PipeFrame l s)
    (current : s.external.current = some l.tid)
    (pathHigh : (reg s .rsi).toNat + 8 ≤ AddressSpace.userAddressLimit) :
    Nonempty (OpenEntry.KernelRoom s.external (reg s .rsi) true) := by
  obtain ⟨proc, n, process, bound⟩ := kernel.nofileLimit
  obtain ⟨ctx, cwd⟩ := kernel.fsContext
  obtain ⟨table, selected, _⟩ := slot.freeFd
  obtain ⟨space, spaceAt, _⟩ := kernel.space
  obtain ⟨task, _, staged, _⟩ := kernel.staged
  have active : s.external.currentTask? = some task := by
    simp [KernelData.currentTask?, current, staged.found]
  have path := slot.pathWord kernel.toKernelStore pathHigh
  simp only [Memory.space, spaceAt, Option.getD_some] at path
  exact ⟨⟨task, proc, n, space, table, ctx, active, process, bound, spaceAt, selected, cwd,
    kernel.idsMapped, kernel.noKvm, path, slot.fdAvailable kernel pipes current⟩⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
