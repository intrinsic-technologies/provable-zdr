import ProvableZdr.Gate.Proof.ReceiveBuffer

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem bytesAt_iff_prefix {s : KernelState} {task space addr} {b : ByteArray}
    (pid : s.external.task? pid1 = some task) (vm : s.external.space? task.space = some space) :
    bytesAt s addr b ↔ (space.readPrefix s.external.backing .read addr b.size).bytes = b.data.toList := by
  let xs := (space.readPrefix s.external.backing .read addr b.size).bytes
  change (do let t ← s.external.task? pid1
             let sp ← s.external.space? t.space
             let l := (sp.readPrefix s.external.backing .read addr b.size).bytes
             guard (l.length == b.size)
             pure (octets l)) = some b ↔ xs = b.data.toList
  simp only [pid,vm,bind,Option.bind]
  change (do guard (xs.length == b.size); pure (octets xs)) = some b ↔ _
  by_cases len : xs.length = b.size
  · simp only [len,beq_self_eq_true,guard,↓reduceIte,pure,bind,Option.bind,Option.some.injEq]
    constructor
    · intro eq
      simpa [octets] using congrArg (fun v : ByteArray => v.data.toList) eq
    · intro eq
      exact ByteArray.ext (by simp [octets,eq])
  · have different : xs ≠ b.data.toList := fun eq => len ((congrArg List.length eq).trans (Array.length_toList))
    simp [len,guard,different,failure,Alternative.failure,bind,Option.bind]

private theorem prefix_join (sp : AddressSpace) (back : BackingStore) (a n k : Nat)
    (full : (sp.readPrefix back .read a n).bytes.length = n) :
    (sp.readPrefix back .read a (n+k)).bytes =
      (sp.readPrefix back .read a n).bytes ++ (sp.readPrefix back .read (a+n) k).bytes := by
  induction n generalizing a with
  | zero => simp [AddressSpace.readPrefix]
  | succ n ih =>
    cases user : AddressSpace.isUserAddress a
    · simp [AddressSpace.readPrefix,user] at full
    cases read : sp.readByte? back .read a with
    | none => simp [AddressSpace.readPrefix,user,read] at full
    | some x =>
      have size : (sp.readPrefix back .read (a+1) n).bytes.length = n := by
        simpa [AddressSpace.readPrefix,user,read] using full
      simp [Nat.succ_add,AddressSpace.readPrefix,user,read,ih (a+1) size,Nat.add_assoc]

/-- Join adjacent body reads at their actual destination in PID 1's memory. -/
theorem bytesAt_append {s : KernelState} {addr} {a b : ByteArray}
    (first : bytesAt s addr a) (second : bytesAt s (addr+a.size) b) :
    bytesAt s addr (a ++ b) := by
  cases pid : s.external.task? pid1 with
  | none => simp [bytesAt,memory,pid] at first
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [bytesAt,memory,pid,vm] at first
    | some sp =>
      have x := (bytesAt_iff_prefix pid vm).mp first
      have y := (bytesAt_iff_prefix pid vm).mp second
      apply (bytesAt_iff_prefix pid vm).mpr
      have full : (sp.readPrefix s.external.backing .read addr a.size).bytes.length = a.size := by
        exact (congrArg List.length x).trans Array.length_toList
      simp [ByteArray.size_append,prefix_join sp _ addr a.size b.size full,x,y]

/-- Recover a protocol field at the start of the receive buffer. -/
theorem bytesAt_prefix {s : KernelState} {addr data n} (old : bytesAt s addr data)
    (bound : n ≤ data.size) : bytesAt s addr (data.extract 0 n) := by
  cases pid : s.external.task? pid1 with
  | none => simp [bytesAt,memory,pid] at old
  | some task =>
    cases vm : s.external.space? task.space with
    | none => simp [bytesAt,memory,pid,vm] at old
    | some sp =>
      have full := (bytesAt_iff_prefix pid vm).mp old
      apply (bytesAt_iff_prefix pid vm).mpr
      rw [show (data.extract 0 n).size = n by simp [ByteArray.size_extract,Nat.min_eq_left bound]]
      rw [VM.readPrefix_take sp _ .read n data.size addr bound,full]
      simp [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop]

/-- Recover the Linux buffer observation from all its PID-1 byte observations. -/
theorem bytesAt_of_observed_bytes {s : KernelState} {task space addr} {b : ByteArray}
    (pid : s.external.task? pid1 = some task) (vm : s.external.space? task.space = some space)
    (seen : ∀ i : Fin b.data.toList.length,
      Control.gateByte s (addr + i.val) = some b.data.toList[i]) :
    bytesAt s addr b := by
  apply (bytesAt_iff_prefix pid vm).mpr
  have full := (Crypto.readPrefix_bytes (space := space) (backing := s.external.backing) b.data.toList addr).mpr (by
    intro i
    have byte := seen i
    by_cases user : AddressSpace.isUserAddress (addr + i.val) = true
    · exact ⟨user,by simpa [Control.gateByte,pid,vm,user] using byte⟩
    · simp [Control.gateByte,pid,user] at byte)
  simpa using full

theorem observed_bytes_of_bytesAt {s : KernelState} {task space addr} {b : ByteArray}
    (pid : s.external.task? pid1 = some task) (vm : s.external.space? task.space = some space)
    (stored : bytesAt s addr b) (i : Fin b.data.toList.length) :
    Control.gateByte s (addr + i.val) = some b.data.toList[i] := by
  have contents := (bytesAt_iff_prefix pid vm).mp stored
  have ⟨user,byte⟩ := (Crypto.readPrefix_bytes (space := space) (backing := s.external.backing) b.data.toList addr).mp (by simpa using contents) i
  simpa [Control.gateByte,pid,vm,user] using byte

end ProvableZdr.Gate.Proof.Receive
