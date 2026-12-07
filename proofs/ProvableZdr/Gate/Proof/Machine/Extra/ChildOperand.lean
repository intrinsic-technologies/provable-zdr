import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs

/-- A successful task read gives the in-place page permission and the physical
byte seen by the processor when the same task is current. -/
theorem current_byte {s : KernelState} {tid addr b}
    (current : s.external.current = some tid) (byte : taskByte s tid addr = some b) :
    addr < LinuxUserProofs.Memory.userLimit ∧
    (∃ m, (LinuxUserProofs.Memory.space s.external).mappingAt? addr = some m ∧ m.pagePermissions.allows .read = true) ∧
    LinuxUserProofs.Memory.byte (LinuxUserProofs.Memory.space s.external) s.external.backing addr = b := by
  cases task : s.external.task? tid with
  | none => simp [taskByte,task] at byte
  | some t =>
    cases space : s.external.space? t.space with
    | none => simp [taskByte,task,space] at byte
    | some spaceValue =>
      have here : LinuxUserProofs.Memory.space s.external = spaceValue := by
        simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,current,task,space]
      rw [here]
      by_cases low : AddressSpace.isUserAddress addr = true
      · simp only [taskByte,task,space,Option.bind_eq_bind,Option.bind_some,low,↓reduceIte] at byte
        cases mapped : spaceValue.mappingAt? addr with
        | none => simp [AddressSpace.readByte?,AddressSpace.resolve,mapped] at byte
        | some m =>
          cases backed : m.backing with
          | none => simp [AddressSpace.readByte?,AddressSpace.resolve,mapped,backed] at byte
          | some page =>
            by_cases allowed : m.permissions.allows .read = true
            · have bound : addr < AddressSpace.userAddressLimit := of_decide_eq_true low
              refine ⟨by unfold AddressSpace.userAddressLimit BackingStore.pageSize at bound
                         unfold LinuxUserProofs.Memory.userLimit
                         omega,⟨m,rfl,?_⟩,?_⟩
              · cases kind : m.kind <;> cases state : m.fileState <;>
                  simpa [AddressSpace.Mapping.pagePermissions,backed,kind,state,
                    AddressSpace.Permissions.allows,Bool.or_assoc] using allowed
              · simpa [LinuxUserProofs.Memory.byte,LinuxUserProofs.Memory.location,AddressSpace.readByte?,AddressSpace.resolve,
                  mapped,backed,allowed] using byte
            · simp [AddressSpace.readByte?,AddressSpace.resolve,mapped,backed,allowed] at byte
      · simp [taskByte,task,low] at byte

/-- The child's checked little-endian operand is readable in the current
machine and has the value consumed by the measured instruction. -/
theorem operand_of_taskBytes {s : KernelState} {tid} {a : BitVec 64} {n : Nat}
    (v : BitVec (8*n)) (positive : 0 < n) (current : s.external.current = some tid)
    (bytes : taskBytes s tid a.toNat (leBytes n v.toNat)) :
    Readable s.external a n ∧ memLoad s.external a (8*n) = v := by
  have result i (inside : i < n) := current_byte current
    (bytes i (by simpa [leBytes] using inside))
  have last := (result (n-1) (by omega)).1
  have bound : a.toNat + n ≤ LinuxUserProofs.Memory.userLimit := by omega
  refine ⟨⟨bound,fun i inside => (result i inside).2.1⟩,?_⟩
  apply memLoad_eq_of_memByte (by omega)
  intro i inside
  have hi : i < n := by omega
  rw [memByte_kernel _ _ (by rw [toNat_add_ofNat bound hi]; exact (result i hi).1),
    toNat_add_ofNat bound hi, (result i hi).2.2]
  simp [leBytes,storedByte,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

/-- Recover the saved task bytes from the processor's operand result. The
address range is also inside Linux's user-copy limit, as at the CALL slots. -/
theorem taskBytes_of_operand {s : KernelState} {tid} {a : BitVec 64} {n : Nat}
    (ref : KernelData.UserExecution s.external tid) (v : BitVec (8*n))
    (bound : a.toNat + n ≤ AddressSpace.userAddressLimit)
    (read : Readable s.external a n) (loaded : memLoad s.external a (8*n) = v) :
    taskBytes s tid a.toNat (leBytes n v.toNat) := by
  obtain ⟨space,lookup⟩ := Option.isSome_iff_exists.mp ref.spacePresent
  have found := TaskAt.lookup ref.toTaskAt
  have here : LinuxUserProofs.Memory.space s.external = space := by
    simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,ref.selected,found,lookup]
  intro i inside
  have hi : i < n := by simpa [leBytes] using inside
  have lower : AddressSpace.isUserAddress (a.toNat+i) = true := decide_eq_true (by change a.toNat+i < _; omega)
  obtain ⟨m,mapped,perm⟩ := read.2 i hi
  change m.pagePermissions.allows .read = true at perm
  rw [here] at mapped
  obtain ⟨page,backed⟩ := LinuxUserProofs.Memory.backed_of_page_permissions perm
  have allows : m.permissions.allows .read = true := by
    cases kind : m.kind <;> cases state : m.fileState <;>
      simpa [AddressSpace.Mapping.pagePermissions,backed,kind,state,AddressSpace.Permissions.allows,Bool.or_assoc] using perm
  have atAddr := toNat_add_ofNat read.1 hi
  have atByte := storedByte_memLoad (n := 8*n) s.external a i (by omega)
  rw [loaded,memByte_kernel _ _ (by rw [atAddr]; have := read.1; omega),here,atAddr] at atByte
  simp only [LinuxUserProofs.Memory.byte,LinuxUserProofs.Memory.location,AddressSpace.resolve,mapped,backed,
    Option.bind_some,Option.map_some] at atByte
  simp only [taskByte,found,lookup,Option.bind_eq_bind,Option.bind_some,lower,↓reduceIte,
    AddressSpace.readByte?,AddressSpace.resolve,mapped,backed,Option.map_some,allows,Option.some.injEq]
  simpa [leBytes,storedByte,Nat.shiftRight_eq_div_pow,Nat.pow_mul] using atByte.symm

end ProvableZdr.Gate.Proof.Extra.ChildTrack
