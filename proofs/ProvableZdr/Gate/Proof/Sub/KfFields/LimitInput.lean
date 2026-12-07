import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitStores
import ProvableZdr.Gate.Contracts.Wire.Memory

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem prefix_byte {sp : AddressSpace} {back : BackingStore} {addr n i}
    (full : (sp.readPrefix back .read addr n).bytes.length = n) (bounded : i < n) :
    addr + i < AddressSpace.userAddressLimit ∧ ∃ v, sp.readByte? back .read (addr+i) = some v := by
  induction n generalizing addr i with
  | zero => omega
  | succ n ih =>
    cases user : AddressSpace.isUserAddress addr
    · simp [AddressSpace.readPrefix,user] at full
    cases byte : sp.readByte? back .read addr with
    | none => simp [AddressSpace.readPrefix,user,byte] at full
    | some v =>
      cases i with
      | zero => exact ⟨by simpa [AddressSpace.isUserAddress] using user,v,byte⟩
      | succ i =>
        simp [AddressSpace.readPrefix,user,byte] at full
        simpa only [Nat.add_right_comm,Nat.add_succ,Nat.succ_add] using
          ih (addr := addr+1) (i := i) full (by omega)

private theorem page_read {sp : AddressSpace} {back : BackingStore} {addr v}
    (read : sp.readByte? back .read addr = some v) :
    ∃ m, sp.mappingAt? addr = some m ∧ m.pagePermissions.allows .read = true := by
  cases found : sp.mappingAt? addr with
  | none => simp [AddressSpace.readByte?,AddressSpace.resolve,found] at read
  | some m =>
    cases backing : m.backing with
    | none => simp [AddressSpace.readByte?,AddressSpace.resolve,found,backing] at read
    | some page =>
      cases allowed : m.permissions.allows .read
      · simp [AddressSpace.readByte?,AddressSpace.resolve,found,backing,allowed] at read
      refine ⟨m,rfl,?_⟩
      cases kind : m.kind <;> cases state : m.fileState <;>
        simpa [AddressSpace.Mapping.pagePermissions,backing,kind,state,AddressSpace.Permissions.allows] using allowed

/-- Reading a full pair in the event source excludes both stack growth and a past-EOF gap.
The trace and the native call select the same task. -/
theorem access_of_memory {s : KernelState} {tid t} {ptr : BitVec 64} {n bytes}
    (selected : s.external.current = some tid) (row : s.external.task? tid = some t)
    (positive : 0 < n) (observed : memory s tid ptr.toNat n = some bytes) :
    VM.AccessOk s.external .read ptr.toNat n := by
  cases vm : s.external.space? t.space with
  | none => simp [memory,row,vm] at observed
  | some sp =>
    by_cases full : (sp.readPrefix s.external.backing .read ptr.toNat n).bytes.length = n
    · apply (privconst% LinuxUserProofs.Musl.WrapperCompose LinuxUserProofs.Musl.accessOk_of_readable)
      constructor
      · have last := (prefix_byte full (i := n-1) (by omega)).1
        unfold AddressSpace.userAddressLimit at last
        unfold LinuxUserProofs.Memory.userLimit
        omega
      · intro i hi
        obtain ⟨_,v,read⟩ := prefix_byte full hi
        obtain ⟨m,found,allowed⟩ := page_read read
        exact ⟨m,by simpa [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,selected,row,vm] using found,allowed⟩
    · simp [memory,row,vm,full,guard,pure,Bind.bind,Option.bind,failure,Alternative.failure] at observed

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
