import ProvableZdr.Gate.Contracts.Cleanup.ScrubStep
import ProvableZdr.Gate.Proof.ScrubProgress
import ProvableZdr.Ladder.Observable
import LinuxUserProofs.Memory.Location

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Writing a byte changes no file data when the resolved backing page is
private. This also covers an address with no backing. -/
theorem scrub_file_frame {s u : KernelState} {addr value}
    (store : u.external = Machine.Platform.writeByte s.external addr value)
    (privatePage : ∀ p off, Memory.location (Memory.space s.external) addr = some (p, off) →
      p ∉ s.external.fileSystem.pages) : ProvableZdr.Ladder.FileSystemUnchanged s u := by
  rw [Memory.writeByte_eq] at store
  constructor
  · rw [store]
  · intro p member off bound
    rw [store]
    change (Memory.writeByte _ _ addr value).read p off = _
    cases loc : Memory.location (Memory.space s.external) addr with
    | none => simp [Memory.writeByte, loc]
    | some cell =>
      obtain ⟨dst, offset⟩ := cell
      have different : (dst,offset) ≠ (p,off) := by
        intro eq
        cases eq
        exact privatePage _ _ loc member
      simp [Memory.writeByte, loc, Memory.read_write _ _ _ _ _ _ (Memory.location_offset _ _ _ _ loc) bound,
        different]

/-- The readability of every address, including the start of a subsequent page,
survives a byte store. Readability depends on the mapping and its permissions. -/
theorem scrub_readable_iff {s u : KernelState} {dst value}
    (store : u.external = Machine.Platform.writeByte s.external dst value) (addr : Nat) :
    (Control.gateByte u addr).isSome = (Control.gateByte s addr).isSome := by
  rw [Memory.writeByte_eq] at store
  unfold Control.gateByte
  rw [store]
  cases t : s.external.task? pid1 with
  | none => simp [KernelData.task?] at t; simp [KernelData.task?, t]
  | some task =>
    dsimp only [KernelData.task?] at t
    simp only [KernelData.task?, t, bind, Option.bind]
    cases pos : s.external.space? task.space with
    | none => simp [KernelData.space?] at pos; simp [KernelData.space?, pos]
    | some space =>
      dsimp only [KernelData.space?] at pos
      simp only [KernelData.space?, pos]
      by_cases user : AddressSpace.isUserAddress addr
      · simp only [user, ↓reduceIte, AddressSpace.readByte?, bind, Option.bind]
        cases viewed : space.resolve addr with
        | none => rfl
        | some v =>
          obtain ⟨m,page,off⟩ := v
          by_cases allow : m.permissions.allows .read <;> simp [allow]
      · simp [user]

theorem gateByte_of_memory {s addr byte} (read : memory s pid1 addr 1 = some (octets [byte])) :
    Control.gateByte s addr = some byte := by
  cases ht : s.external.task? pid1 with
  | none => simp [memory, ht] at read
  | some t =>
    cases hs : s.external.space? t.space with
    | none => simp [memory, ht, hs] at read
    | some sp =>
      cases user : AddressSpace.isUserAddress addr <;>
        cases b : sp.readByte? s.external.backing .read addr <;>
        simp [memory, ht, hs, AddressSpace.readPrefix, user, b, octets, guard, pure, bind,
          Option.bind, failure, Alternative.failure] at read
      subst_vars
      simp [Control.gateByte, ht, hs, user, b]

/-- Writing the same fill byte cannot disturb a previous observation of that
byte, even at another virtual address backed by the same physical location. -/
theorem scrub_keeps_fill {s u : KernelState} {dst addr fill}
    (ref : KernelData.UserExecution s.external pid1)
    (store : u.external = Machine.Platform.writeByte s.external dst fill)
    (read : Control.gateByte s addr = some fill) : Control.gateByte u addr = some fill := by
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have hs : s.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have cur : Memory.space s.external = ref.space := by
    simp [Memory.space, KernelData.currentSpace?, KernelData.currentTask?, ref.selected, ht, hs]
  rw [Memory.writeByte_eq, cur] at store
  have ht' : u.external.task? pid1 = some ref.task := by rw [store]; exact ht
  have hs' : u.external.space? ref.task.space = some ref.space := by rw [store]; exact hs
  cases valid : AddressSpace.isUserAddress addr <;> simp [Control.gateByte,ht,hs,valid] at read
  simp only [Control.gateByte, ht', hs', bind, Option.bind, valid, ↓reduceIte]
  rw [store]
  exact fill_read (dst := dst) read (.inr rfl)

end ProvableZdr.Gate.Proof.Cleanup
