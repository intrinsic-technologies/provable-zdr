import LinuxUser.Syscalls.Files.Descriptor

/-!
# Descriptor-table lemmas without reservations (lean-x86)

In lean-x86, `FileTable` holds only `descriptors` and `highWaterMark`: AF_UNIX sockets
and descriptor reservations are absent, so a slot is occupied exactly when a descriptor is
installed in it, and `insert` raises `highWaterMark`.

This module defines the reservation-free predicates and helper lemmas used by the gate proofs:
- `FileTable.reserved` is always empty (`reserved_eq`, `reserved_contains`);
- `FileTable.occupied` tests whether a descriptor is installed (`occupied_eq`), and
  `lowestFree_eq` / `hasFree_eq` express `lowestFree` and `hasFree` via `occupied`;
- `FileTable.retainCapacity`, `reserve`, `abandonReservation`, `installReserved`,
  `Files.retainCapacity`, and `Wait.descriptorReservation?` (always `none`) give the vacuous
  reservation interface on this table.
-/

namespace LinuxUser

namespace FileTable

/-- No slot is reserved on lean-x86. -/
def reserved (_table : FileTable) : Std.TreeSet DescriptorNumber compare := ∅

@[simp] theorem reserved_eq (table : FileTable) : table.reserved = ∅ := rfl

@[simp] theorem reserved_contains (table : FileTable) (descriptor : DescriptorNumber) :
    table.reserved.contains descriptor = false := by
  simp [reserved]

/-- Occupancy test: a descriptor is installed in the slot (nothing is reserved). -/
def occupied (table : FileTable) (descriptor : DescriptorNumber) : Bool :=
  (table.descriptors.get? descriptor).isSome

theorem occupied_eq (table : FileTable) (descriptor : DescriptorNumber) :
    table.occupied descriptor = (table.descriptors.get? descriptor).isSome := rfl

theorem not_occupied (table : FileTable) (descriptor : DescriptorNumber) :
    (!table.occupied descriptor) = (table.descriptors.get? descriptor).isNone := by
  unfold occupied
  cases table.descriptors.get? descriptor <;> rfl

/-- `lowestFree` expressed in terms of `occupied`. -/
theorem lowestFree_eq (table : FileTable) (limit : Nat) (minimum descriptor : DescriptorNumber) :
    table.lowestFree limit minimum descriptor =
      (minimum ≤ descriptor && descriptor < limit && !table.occupied descriptor &&
        (List.range descriptor).all fun candidate => candidate < minimum || table.occupied candidate) := by
  rw [not_occupied]
  rfl

/-- The old `retainCapacity`: Linux keeps the bitmap words `expand_files` allocated. -/
def retainCapacity (table : FileTable) (descriptor : DescriptorNumber) : FileTable :=
  let capacity := (descriptor / slotsPerWord + 1) * slotsPerWord
  { table with highWaterMark := max table.highWaterMark capacity }

@[simp] theorem retainCapacity_descriptors (table : FileTable) (descriptor : DescriptorNumber) :
    (table.retainCapacity descriptor).descriptors = table.descriptors := rfl

/-- The old `abandonReservation`: nothing is reserved, so it fails. -/
def abandonReservation (table : FileTable) (descriptor : DescriptorNumber) : Option FileTable :=
  if table.reserved.contains descriptor then some table else none

@[simp] theorem abandonReservation_none (table : FileTable) (descriptor : DescriptorNumber) :
    table.abandonReservation descriptor = none := by
  simp [abandonReservation]

end FileTable

/-- No wait holds a descriptor reservation on lean-x86 (the old one was a unix accept's). -/
def Wait.descriptorReservation? : Wait → Option Nat := fun _ => none

@[simp] theorem Wait.descriptorReservation?_eq (wait : Wait) : wait.descriptorReservation? = none := rfl

namespace Syscalls.Files

/-- The old `Files.retainCapacity`: keep the caller's table capacity for `fd`. -/
def retainCapacity (fd : DescriptorNumber) : SysM Unit := do
  let caller ← getCurrentTask
  modifyKernel (·.modifyFileTable caller.fileTable (·.retainCapacity fd))

end Syscalls.Files

end LinuxUser
