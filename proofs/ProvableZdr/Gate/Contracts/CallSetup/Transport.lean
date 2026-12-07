import ProvableZdr.Gate.Contracts.CallSetup.Site
import LinuxUserProofs.Step.TwoProcessFrame

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- Read permissions and mappings depend only on the page tables. -/
theorem read_present (space : AddressSpace) (first last : BackingStore) (a : Nat) :
    (space.readByte? last .read a).isSome = (space.readByte? first .read a).isSome := by
  cases h : space.resolve a with
  | none => simp [AddressSpace.readByte?, h]
  | some cell =>
    rcases cell with ⟨m, bp, off⟩
    by_cases ok : m.permissions.allows .read = true <;> simp [AddressSpace.readByte?, h, ok]

/-- At a byte physically separate from the pushed return word the value is unchanged. -/
theorem Push.read {e} (p : Push e) (space : AddressSpace) (a : Nat)
    (sep : ∀ i < 8, TwoProcessFrame.SeparatedAt (LinuxUserProofs.Memory.space e.before.external)
      space (pushAddr e.before + BitVec.ofNat 64 i).toNat a) :
    space.readByte? e.after.external.backing .read a =
      space.readByte? e.before.external.backing .read a := by
  have same := (TwoProcessFrame.memStore_frame e.before.external (pushAddr e.before)
    (BitVec.add (n := 64) e.before.RIP 5) space a sep).2
  rw [← p.store] at same
  cases h : space.resolve a with
  | none => simp [AddressSpace.readByte?, h]
  | some cell =>
    rcases cell with ⟨m,bp,off⟩
    simp [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.location, h] at same
    simp [AddressSpace.readByte?, h, same]

private theorem prefix_eq {space : AddressSpace} {first last : BackingStore} (a n : Nat)
    (read : ∀ i < n, space.readByte? last .read (a+i) = space.readByte? first .read (a+i)) :
    space.readPrefix last .read a n = space.readPrefix first .read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have head := read 0 (Nat.succ_pos _)
    simp only [Nat.add_zero] at head
    have tail := ih (a+1) (fun i hi => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using read (i+1) (by omega))
    simp [AddressSpace.readPrefix, head, tail]

theorem Push.bytes {e task space a data} (push : Push e)
    (pid : e.before.external.task? pid1 = some task)
    (vm : e.before.external.space? task.space = some space)
    (read : ∀ i < data.size, space.readByte? e.after.external.backing .read (a+i) =
      space.readByte? e.before.external.backing .read (a+i))
    (old : bytesAt e.before a data) : bytesAt e.after a data := by
  have pid' : e.after.external.task? pid1 = some task := by rw [push.tables]; exact pid
  have vm' : e.after.external.space? task.space = some space := by rw [push.tables]; exact vm
  simpa only [bytesAt, memory, pid, vm, pid', vm', bind, Option.bind, prefix_eq a data.size read]
    using old

end ProvableZdr.Gate.Proof.CallSetup
