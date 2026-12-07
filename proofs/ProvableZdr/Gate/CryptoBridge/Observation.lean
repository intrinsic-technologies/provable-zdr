import LinuxUserProofs.Bridge.Memory
import ProvableZdr.Spec.Gate.Trace

/-! Observations shared by the P-256, HKDF and AES-GCM return proofs. -/

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- RAM contents at consecutive virtual addresses, in increasing address order. -/
def HoldsBytes (ram : Ram) (base : Nat) (bytes : List UInt8) : Prop :=
  ∀ (i : Nat) (hi : i < bytes.length), ram[BitVec.ofNat 64 (base + i)]? = some bytes[i]

private theorem readByte_of_observed {watch ram space backing}
    (h : Bytes watch ram space backing) (addr : Nat) (bound : addr < AddressSpace.userAddressLimit)
    (watched : watch (BitVec.ofNat 64 addr)) :
    AddressSpace.isUserAddress addr = true ∧
    space.readByte? backing .read addr = ram[BitVec.ofNat 64 addr]? := by
  obtain ⟨low, m, mapped, permitted, value⟩ := h _ watched
  have addrEq : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt (by
    have : AddressSpace.userAddressLimit ≤ 2^64 := by decide
    omega)
  rw [addrEq] at low mapped value
  obtain ⟨page, present⟩ := Memory.backed_of_page_permissions permitted
  have allowed : m.permissions.allows .read = true := by
    cases hk : m.kind <;> cases hf : m.fileState <;>
      simpa [AddressSpace.Mapping.pagePermissions, present, hk, hf,
        AddressSpace.Permissions.allows, Bool.or_assoc] using permitted
  refine ⟨decide_eq_true bound, ?_⟩
  simp [value, AddressSpace.readByte?, Memory.byte, Memory.location,
    AddressSpace.resolve, mapped, present, allowed]

/-- A complete watched RAM range survives the syscall-style read, including its fault indicator.
The two memories can have different representations and the task can be parked. -/
theorem readPrefix_of_ram {watch ram space backing}
    (obs : Bytes watch ram space backing) (base : Nat) (bs : List UInt8)
    (bound : base + bs.length ≤ AddressSpace.userAddressLimit)
    (watched : ∀ i < bs.length, watch (BitVec.ofNat 64 (base + i)))
    (holds : HoldsBytes ram base bs) :
    space.readPrefix backing .read base bs.length = ⟨bs, none⟩ := by
  induction bs generalizing base with
  | nil => rfl
  | cons byte bs ih =>
    have n : base + (bs.length + 1) ≤ AddressSpace.userAddressLimit := bound
    have w := watched 0 (by simp)
    simp only [Nat.add_zero] at w
    obtain ⟨user, rd⟩ := readByte_of_observed obs base (by omega) w
    have hd := holds 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hd
    rw [hd] at rd
    have tail := ih (base + 1) (by omega) (by
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using watched (i+1) (by simpa using hi)) (by
      intro i hi
      have cell := holds (i + 1) (by simpa using hi)
      change ram[BitVec.ofNat 64 (base + (i + 1))]? = some bs[i] at cell
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using cell)
    simp [AddressSpace.readPrefix, user, rd, tail]

/-- The gate trace observer reads the same bytes, at the task's original output pointer. -/
theorem memory_of_ram {watch ram s tid task space}
    (taskAt : s.external.task? tid = some task)
    (spaceAt : s.external.space? task.space = some space)
    (obs : Bytes watch ram space s.external.backing) (base : Nat) (bs : ByteArray)
    (bound : base + bs.size ≤ AddressSpace.userAddressLimit)
    (watched : ∀ i < bs.size, watch (BitVec.ofNat 64 (base + i)))
    (holds : HoldsBytes ram base bs.data.toList) :
    Spec.Gate.memory s tid base bs.size = some bs := by
  have len : bs.data.toList.length = bs.size := by
    rw [Array.length_toList, ByteArray.size_data]
  have hprefix := readPrefix_of_ram obs base bs.data.toList (len.symm ▸ bound)
    (len.symm ▸ watched) holds
  rw [len] at hprefix
  simp [Spec.Gate.memory, taskAt, spaceAt, hprefix, len, Spec.Gate.octets, guard]

end ProvableZdr.Gate.CryptoBridge
