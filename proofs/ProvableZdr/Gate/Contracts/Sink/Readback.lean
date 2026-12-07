import ProvableZdr.Spec.Gate.Trace
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUserProofs ProvableZdr.Spec.Gate

private theorem readPrefix_bytes {space : AddressSpace} {backing : BackingStore} {addr : Nat}
    (bytes : List UInt8) (bound : addr + bytes.length ≤ AddressSpace.userAddressLimit)
    (loads : ∀ (i : Nat) (hi : i < bytes.length),
      space.readByte? backing .read (addr + i) = some bytes[i]) :
    (space.readPrefix backing .read addr bytes.length).bytes = bytes := by
  induction bytes generalizing addr with
  | nil => rfl
  | cons x xs ih =>
    have user : AddressSpace.isUserAddress addr = true := by
      simp only [AddressSpace.isUserAddress, decide_eq_true_eq]; simp at bound; omega
    have head := loads 0 (by simp)
    have tail := ih (addr := addr + 1) (by simp at bound; omega) (fun i hi => by
      have next := loads (i+1) (by simp [hi])
      change space.readByte? backing .read (addr + (i+1)) = some xs[i] at next
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using next)
    simp only [Nat.add_zero, List.getElem_cons_zero] at head
    simp [AddressSpace.readPrefix, user, head, tail]

/-- Observe the returned part of a kernel copy in PID 1's actual mappings. `stored`
describes all the bytes the scatter copied. A short copy may report a smaller
number when it faults inside a pipe buffer. Only the returned prefix is observed. -/
theorem memory_after_copy {s : KernelState} {task : Task} {space : AddressSpace}
    {addr n : Nat} {backing : BackingStore} {copied : List UInt8}
    (found : s.external.task? pid1 = some task) (mapped : s.external.space? task.space = some space)
    (stored : space.writeBytes backing addr copied = some s.external.backing)
    (allocated : ∀ i, i < copied.length → ∃ page offset,
      LinuxUserProofs.Memory.location space (addr + i) = some (page, offset) ∧ page < backing.nextPage)
    (injective : ∀ i, i < copied.length → ∀ j, j < copied.length → i ≠ j →
      ∀ cell, LinuxUserProofs.Memory.location space (addr + i) = some cell → LinuxUserProofs.Memory.location space (addr + j) ≠ some cell)
    (reported : n ≤ copied.length) (bound : addr + n ≤ AddressSpace.userAddressLimit)
    (readable : ∀ i, i < n → (space.readByte? s.external.backing .read (addr + i)).isSome = true) :
    memory s pid1 addr n = some (octets (copied.take n)) := by
  have length : (copied.take n).length = n := by simp [Nat.min_eq_left reported]
  have loads (i : Nat) (hi : i < (copied.take n).length) :
      space.readByte? s.external.backing .read (addr + i) = some (copied.take n)[i] := by
    have inside : i < n := length ▸ hi
    have written := VM.byte_writeBytes_self stored allocated injective i (by omega)
    have access := readable i inside
    cases loc : space.resolve (addr + i) with
    | none => simp [AddressSpace.readByte?, loc] at access
    | some pair =>
      obtain ⟨m, p, off⟩ := pair
      simp [AddressSpace.readByte?, loc] at access
      simpa [AddressSpace.readByte?, LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.location, loc, access] using
        congrArg some written
  have readBack := readPrefix_bytes (copied.take n) (by simpa [length]) loads
  rw [length] at readBack
  simp [memory, found, mapped, readBack, length, guard, Option.pure_def]

end ProvableZdr.Gate.Contracts.Sink
