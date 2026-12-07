import ProvableZdr.Gate.Proof.SegmentLayout
import ProvableZdr.Gate.Proof.PrivateWrites
import ProvableZdr.Gate.CryptoBridge.Mapping
import ProvableZdr.Gate.CryptoBridge.Footprint

namespace ProvableZdr.Gate.Proof.Crypto

open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs CryptoBridge

/-- Each resident text address is executable and reads its actual release byte. -/
def ExecutableText (space : AddressSpace) (backing : BackingStore) (text : Text) : Prop :=
  ∀ off < text.lengths.size, ∃ m page,
    space.mappingAt? (text.base + off) = some m ∧ m.backing = some page ∧
    m.pagePermissions.execute = true ∧ LinuxUserProofs.Memory.byte space backing (text.base + off) =
      Qemu.image.byte (text.fileOffset + off)

/-- Writes to the range proceed directly on resident anonymous pages. -/
def WritableData (space : AddressSpace) (backing : BackingStore) (range : Nat × Nat) : Prop :=
  ∀ a, inRange range a → ∃ m page, space.mappingAt? a = some m ∧ m.backing = some page ∧
    page < backing.nextPage ∧ m.kind = .privateAnonymous ∧
    m.pagePermissions = {read := true, write := true}

private def textSegment (w : Wrapper) : LoadSegment := match w with
  | .secretKey | .publicKey | .sec1 | .ecdh => ⟨5, 0x1000, 0x100000, 0x1ce9f, 0x1ce9f, 4096⟩
  | .extract | .expand => ⟨5, 0x2b000, 0x20000000, 0x1c1cd, 0x1c1cd, 4096⟩
  | .openGcm | .sealGcm => ⟨5, 0x4a000, 0x30000000, 0xaaaf, 0xaaaf, 4096⟩

theorem readToByte {space : AddressSpace} {backing : BackingStore} {addr b}
    (read : space.readByte? backing .read addr = some b) :
    LinuxUserProofs.Memory.byte space backing addr = b := by
  unfold AddressSpace.readByte? at read
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
  cases mapped : space.resolve addr with
  | none => simp [mapped] at read
  | some result =>
    obtain ⟨m, page, offset⟩ := result
    simp [mapped] at read ⊢
    exact read.2

theorem executableText_of_layout {h s space} (layout : Control.ImageLayout h s)
    (vm : s.external.space? ⟨0⟩ = some space) (w : Wrapper) :
    ExecutableText space s.external.backing w.text := by
  let seg := textSegment w
  have member : seg ∈ Qemu.image.loads := by
    cases w <;> repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have geometry : seg.vaddr = w.text.base ∧ seg.offset = w.text.fileOffset ∧
      w.text.lengths.size = seg.memsz ∧ seg.filesz = seg.memsz ∧ seg.permissions.write = false ∧
      seg.permissions.execute = true := by cases w <;> decide +kernel
  obtain ⟨base, file, size, fileSize, ro, rx⟩ := geometry
  intro off within
  rw [size] at within
  obtain ⟨sp,m,page,found,mapped,back,perms,_,content⟩ := layout.segment member within
  obtain rfl := Option.some.inj (found.symm.trans vm)
  rw [← base, ← file]
  refine ⟨m, page, mapped, back, ?_, readToByte (content ro (fileSize.symm ▸ within))⟩
  cases k : m.kind <;> cases f : m.fileState <;>
    simp [AddressSpace.Mapping.pagePermissions, back, perms, k, f, rx]

private theorem writable_of_layout {h s space} (layout : Control.ImageLayout h s)
    (privatePages : Control.PrivateWrites s.external) (vm : s.external.space? ⟨0⟩ = some space)
    {seg : LoadSegment} (member : seg ∈ Qemu.image.loads)
    (rwPerm : seg.permissions = {read := true, write := true}) :
    WritableData space s.external.backing (seg.vaddr, seg.memsz) := by
  intro a inRange
  obtain ⟨lower, upper⟩ := inRange
  change seg.vaddr ≤ a at lower
  change a < seg.vaddr + seg.memsz at upper
  obtain ⟨sp,m,page,lookup,mapped,back,perms,alloc,_⟩ := layout.segment member (off := a - seg.vaddr) (by omega)
  obtain rfl := Option.some.inj (lookup.symm.trans vm)
  rw [Nat.add_sub_of_le lower] at mapped
  have kind := privatePages.anonymous _ vm a m mapped (by rw [perms, rwPerm])
  refine ⟨m, page, mapped, back, alloc, kind, ?_⟩
  simp [AddressSpace.Mapping.pagePermissions, back, kind, perms, rwPerm]

theorem arena_of_layout {h s space} (layout : Control.ImageLayout h s)
    (privatePages : Control.PrivateWrites s.external) (vm : s.external.space? ⟨0⟩ = some space)
    (w : Wrapper) : WritableData space s.external.backing w.arena := by
  let seg : LoadSegment := ⟨6, 0, w.arena.1, 0, w.arena.2, 4096⟩
  exact writable_of_layout layout privatePages vm (seg := seg) (by
    cases w <;> repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem) (by cases w <;> decide +kernel)

theorem gateData_of_layout {h s space} (layout : Control.ImageLayout h s)
    (privatePages : Control.PrivateWrites s.external) (vm : s.external.space? ⟨0⟩ = some space) :
    WritableData space s.external.backing (0x408000, 0x14c728) :=
  writable_of_layout layout privatePages vm (seg := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩) (by
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem) rfl

end ProvableZdr.Gate.Proof.Crypto
