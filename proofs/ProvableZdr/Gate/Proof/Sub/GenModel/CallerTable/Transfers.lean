import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Group
import ProvableZdr.Gate.Proof.Machine.ChildTransfers

/-! # `read` (0), `write` (1), `readv` (19) and `writev` (20)

On the kinds of open description the caller holds: a regular file, a pipe end, an AF_VSOCK socket
or a driver file. The one exit is the fatal `SIGPIPE` of a write to a pipe without a reader, which
kills the caller's group, not namespace init's (`From.fatal`). -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

variable {T : FileTableId}

macro_rules
  | `(tactic| ctwalk_lemma) => `(tactic| with_reducible refine From.fatal (by assumption) _)

/-- A row edit that keeps the row's table, group and liveness. -/
macro "rows_same" : tactic => `(tactic| ((try dsimp only) <;> first
  | exact .refl _
  | exact ⟨rfl, rfl, fun h => h⟩
  | (split <;> first | exact .refl _ | exact ⟨rfl, rfl, fun h => h⟩)))

macro_rules
  | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); exact Kept.of_edits (Edits.of_map _ (fun _ _ => by rows_same) rfl)))
macro_rules
  | `(tactic| ctwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _ _); exact Kept.of_edits (Edits.modifyTask _ _ _ (fun _ => by rows_same))))

/-- An operation that only reads. -/
theorem From.of_reads {G : ProcessId} {origin : KernelData} {α : Type} {op : SysM α}
    (reads : ProvableZdr.Gate.Proof.Walk.Reads op) : Walk.From (Kept T G) origin op :=
  fun prior ran => by rw [reads ran]; exact prior

theorem reads_copyLoop (vector n : Nat) (xs : List Iovec) :
    ProvableZdr.Gate.Proof.Walk.Reads (copyIovecs.loop vector n xs) := by
  induction n generalizing xs with
  | zero => rintro _ _ _ ⟨⟩; rfl
  | succ n ih =>
    simp only [copyIovecs.loop]
    repeat' first
      | with_reducible apply ProvableZdr.Gate.Proof.Walk.Reads.readBytes
      | with_reducible apply ProvableZdr.Gate.Proof.Walk.Reads.access
      | with_reducible apply ProvableZdr.Gate.Proof.Walk.Reads.space
      | with_reducible apply ih
      | reads_step

macro_rules
  | `(tactic| ctwalk_lemma) => `(tactic| with_reducible exact From.of_reads (reads_copyLoop _ _ _))

/-- A loop over a range. -/
theorem From.forInRange {G : ProcessId} {origin : KernelData} {β : Type} (r : Std.Legacy.Range)
    (init : β) (f : Nat → β → SysM (ForInStep β)) (each : ∀ x b, Walk.From (Kept T G) origin (f x b)) :
    Walk.From (Kept T G) origin (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Walk.From.forIn _ _ _ each

macro_rules
  | `(tactic| ctwalk_lemma) => `(tactic| with_reducible refine From.forInRange _ _ _ (fun _ _ => ?_))

set_option maxHeartbeats 4000000 in
theorem pipeRead_walk {origin : KernelData} (ap : Apart T .namespaceInit origin) (file : OpenFileId)
    (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    Walk.From (Kept T .namespaceInit) origin (Pipe.read file opened id buffer count) := by
  unfold Pipe.read
  repeat' ctwalk

set_option maxHeartbeats 4000000 in
theorem pipeWrite_walk {origin : KernelData} (ap : Apart T .namespaceInit origin) (file : OpenFileId)
    (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    Walk.From (Kept T .namespaceInit) origin (Pipe.write file opened id buffer count) := by
  unfold Pipe.write
  repeat' ctwalk

set_option maxHeartbeats 4000000 in
theorem pipeVector_walk {origin : KernelData} (ap : Apart T .namespaceInit origin)
    (file : OpenFileId) (opened : OpenFile) (id : PipeId) (address : BitVec 64) (count : BitVec 32)
    (write : Bool) :
    Walk.From (Kept T .namespaceInit) origin (Pipe.vector file opened id address count write) := by
  unfold Pipe.vector
  repeat' ctwalk

set_option maxHeartbeats 4000000 in
theorem vsockReceive_walk {origin : KernelData} (ap : Apart T .namespaceInit origin)
    (iter : SocketTransfer) (resuming : Bool) :
    Walk.From (Kept T .namespaceInit) origin (Socket.Vsock.receive iter resuming) := by
  unfold Socket.Vsock.receive
  repeat' ctwalk

set_option maxHeartbeats 4000000 in
theorem vsockSend_walk {origin : KernelData} (ap : Apart T .namespaceInit origin)
    (iter : SocketTransfer) :
    Walk.From (Kept T .namespaceInit) origin (Socket.Vsock.send iter) := by
  unfold Socket.Vsock.send
  repeat' ctwalk

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
