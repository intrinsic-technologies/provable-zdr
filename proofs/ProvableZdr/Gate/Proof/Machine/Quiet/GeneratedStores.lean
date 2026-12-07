import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import LinuxUserProofs.Step.DataModel

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem writable_private {m : AddressSpace.Mapping} (permitted : m.pagePermissions.write = true) :
    m.showsFile = false := by
  cases back : m.backing <;> cases kind : m.kind <;> cases state : m.fileState <;>
    simp_all [AddressSpace.Mapping.pagePermissions, AddressSpace.Mapping.showsFile]

/-- A physical write to a byte that passed the mapping's hardware write permission cannot reach an inode page. -/
theorem generatedWriteByte {k : KernelData} (sealed : FilePagesSealed k) (address : Nat) (byte : UInt8)
    {m : AddressSpace.Mapping} (found : (LinuxUserProofs.Memory.space k).mappingAt? address = some m)
    (permitted : m.pagePermissions.write = true) :
    Files.InodeFrame k (Machine.Platform.writeByte k address byte) ∧
      FilePagesSealed (Machine.Platform.writeByte k address byte) := by
  have current := Memory.space_present k address m found
  obtain ⟨t, _, space⟩ := Option.bind_eq_some_iff.mp current
  obtain ⟨p, bp⟩ := Memory.backed_of_page_permissions (access := .write) permitted
  have outside : p ∉ k.fileSystem.pages := fun mem =>
    Bool.noConfusion ((writable_private permitted).symm.trans (sealed.views t.space _ space _ m p found bp mem))
  have resolve : (LinuxUserProofs.Memory.space k).resolve address = some (m, p, address % BackingStore.pageSize) := by
    simp [AddressSpace.resolve, found, bp]
  simp only [Machine.Platform.writeByte, current, AddressSpace.writeByte, resolve]
  refine ⟨⟨rfl, ?_⟩, sealed.same rfl rfl rfl⟩
  intro page mem off inside
  have ne : p ≠ page := fun h => outside (h ▸ mem)
  exact (Memory.read_write _ _ _ _ _ byte (Nat.mod_lt _ (by decide)) inside).trans
    (ite_eq_right (fun same => ne (congrArg Prod.fst same)))

/-- The generated multi-byte store writes precisely the checked range, preserving every file byte. -/
theorem generatedMemStore {k : KernelData} (sealed : FilePagesSealed k) (addr : BitVec 64)
    {n : Nat} (v : BitVec n) (bound : addr.toNat + n / 8 ≤ 2 ^ 64)
    (access : Accessible .Memory_Write k addr (n / 8)) :
    Files.InodeFrame k (X86Proofs.memStore k addr v) ∧ FilePagesSealed (X86Proofs.memStore k addr v) := by
  let I := fun u : KernelData => LinuxUserProofs.Memory.space u = LinuxUserProofs.Memory.space k ∧ Files.InodeFrame k u ∧ FilePagesSealed u
  suffices done_ : I (X86Proofs.memStore k addr v) from done_.2
  apply List.foldlRecOn (motive := I) _ _ ⟨rfl, .refl k, sealed⟩
  intro u held i mem
  have lt := List.mem_range.mp mem
  obtain ⟨m, found, permission⟩ := access i lt
  have offset : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  let x := (addr + BitVec.ofNat 64 i).toNat
  let byte := UInt8.ofNat (v.toNat >>> (8 * i))
  have mapped : (LinuxUserProofs.Memory.space u).mappingAt? x = some m := by
    simpa only [held.1, x, offset] using found
  have h := generatedWriteByte held.2.2 x byte mapped permission
  exact ⟨(Memory.writeByte_space u x byte).trans held.1, held.2.1.trans h.1, h.2⟩

end ProvableZdr.Gate.Proof.Quiet
