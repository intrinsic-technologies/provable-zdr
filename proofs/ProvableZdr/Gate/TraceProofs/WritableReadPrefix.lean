import LinuxUserProofs.Process.KernelAccessPair
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.VM.WritablePrefix

/-! The regular-file read's writable prefix follows from the allocated destination mappings. -/
namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUserProofs.VM

private theorem readPrefix_byte (sp : AddressSpace) (store : BackingStore) (access : AddressSpace.Access)
    (address length i : Nat) (inside : i < (sp.readPrefix store access address length).bytes.length) :
    (sp.readByte? store access (address + i)).isSome = true := by
  induction length generalizing address i with
  | zero => cases inside
  | succ length ih =>
    simp only [AddressSpace.readPrefix] at inside
    split at inside
    · cases inside
    · split at inside
      · cases inside
      next byte found =>
        cases i with
        | zero => simp only [Nat.add_zero,found,Option.isSome_some]
        | succ i =>
          have next := ih (address+1) i (Nat.lt_of_succ_lt_succ inside)
          rw [show address + (i+1) = (address+1)+i by omega]
          exact next

/-- Every byte before a read's first destination fault is writable in place when
the range has no file pages to copy and each mapped backing page is allocated. -/
theorem writablePrefix_of_allocated {k : KernelData} {sp : AddressSpace} (address : BitVec 64) (length : Nat)
    (selected : k.currentSpace? = some sp) (user : AddressSpace.isUserRange address.toNat length = true)
    (allocated : MappedPagesAllocated sp k.backing) (privatePages : NoFilePages sp address.toNat length) :
    WritablePrefixAllocated k address.toNat length := by
  intro space found n bound within
  obtain rfl := Option.some.inj (found.symm.trans selected)
  have active : Memory.space k = space := by simp only [Memory.space,found,Option.getD_some]
  have limit : address.toNat + length ≤ Memory.userLimit := by
    have bounds := Bool.and_eq_true_iff.mp user
    have start : address.toNat ≤ AddressSpace.userAddressLimit := of_decide_eq_true bounds.1
    have len : length ≤ AddressSpace.userAddressLimit - address.toNat := of_decide_eq_true bounds.2
    have layout : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
    omega
  have accessible : Accessible .Memory_Write k address n := by
    intro i less
    have byte := readPrefix_byte space k.backing .write address.toNat length i (Nat.lt_of_lt_of_le less within)
    simp only [AddressSpace.readByte?,AddressSpace.resolve] at byte
    cases mapped : space.mappingAt? (address.toNat+i) with
    | none => simp only [mapped,Option.bind_none] at byte; contradiction
    | some m =>
      obtain ⟨page,backed⟩ : ∃ p, m.backing = some p := by
        cases h : m.backing with
        | none => simp only [mapped,h,Option.bind_some,Option.map_none] at byte; contradiction
        | some p => exact ⟨p,rfl⟩
      have allowed : m.permissions.allows .write = true := by
        cases perm : m.permissions.allows .write with
        | false => simp [mapped,backed,perm] at byte
        | true => rfl
      have safe := privatePages _ (Nat.div_le_div_right (Nat.le_add_right _ i))
        (Nat.div_le_div_right (show address.toNat+i ≤ address.toNat+length-1 by omega)) m mapped
      refine ⟨m,by simpa only [active] using mapped,?_⟩
      change m.pagePermissions.allows .write = true
      cases m with
      | mk backing perm kind grows state =>
        change backing = some page at backed
        subst backing
        cases kind <;> cases state <;> first | exact allowed | cases safe
  have full := VM.accessiblePrefix_of_accessible k address n .Memory_Write (.inr rfl) accessible
    (by omega) (by
      intro addr page off located
      rw [active] at located
      simp only [Memory.location,AddressSpace.resolve] at located
      cases mapped : space.mappingAt? addr with
      | none => simp only [mapped,Option.bind_none,Option.map_none] at located; contradiction
      | some m =>
        cases backed : m.backing with
        | none => simp only [mapped,backed,Option.bind_some,Option.map_none] at located; contradiction
        | some p =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (by simpa only [mapped,backed,Option.bind_some,Option.map_some] using located))
          exact of_decide_eq_true (allocated _ m _ mapped backed))
  simpa only [active,Machine.Platform.access] using full

end LinuxUserProofs.EngineProjection
