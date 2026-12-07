import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitPair

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack

private theorem readPrefix_eq {space : AddressSpace} {backing : BackingStore} {a : Nat} (bytes : List UInt8)
    (point : ∀ n (lt : n < bytes.length), AddressSpace.isUserAddress (a + n) = true ∧
      space.readByte? backing .read (a + n) = some bytes[n]) :
    (space.readPrefix backing .read a bytes.length).bytes = bytes := by
  induction bytes generalizing a with
  | nil => rfl
  | cons b rest ih =>
    have first := point 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at first
    have tail := ih (a := a + 1) fun n lt => by
      have after := point (n + 1) (by simpa using lt)
      simpa only [Nat.add_assoc,Nat.add_comm 1 n,List.getElem_cons_succ] using after
    simp [AddressSpace.readPrefix,first.1,first.2,tail]

/-- The pointwise reads in a nonempty child buffer determine the bytes archived
by the trace, including when a different task is scheduled. -/
theorem memory_of_taskBytes {s tid a} {bytes : List UInt8}
    (nonempty : 0 < bytes.length) (read : taskBytes s tid a bytes) :
    memory s tid a bytes.length = some (octets bytes) := by
  have one := read 0 nonempty
  cases task : s.external.task? tid with
  | none => simp [taskByte,task] at one
  | some t =>
    cases space : s.external.space? t.space with
    | none => simp [taskByte,task,space] at one
    | some vm =>
      have full := readPrefix_eq (a := a) (space := vm) (backing := s.external.backing) bytes fun n lt => by
        have byte := read n lt
        simp only [taskByte,task,space,Option.bind_eq_bind,Option.bind_some] at byte
        split at byte
        next user => exact ⟨user,byte⟩
        next => contradiction
      simp [memory,task,space,full,guard]

theorem memory_of_pair {s tid} (c : LimitCall)
    (read : taskBytes s tid 0x447bb0 (Syscalls.Prlimit64.encode (fixedLimit (value c)))) :
    memory s tid 0x447bb0 16 = some (octets (Syscalls.Prlimit64.encode (fixedLimit (value c)))) := by
  exact memory_of_taskBytes (by cases c <;> decide) read

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
