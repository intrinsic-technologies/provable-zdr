import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeBodies
import ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Sub.IoRetry.GrewWalk

private theorem ownedIovecs (sp : AddressSpaceId) (vector : BitVec 64) (count : Nat) :
    Own sp (OwnState sp) (importUserIovecs vector count) := by
  -- lean-x86: the allocation choice peeks a leading error first.
  have peek : Own sp (OwnState sp) peekError? := by
    unfold peekError? peekAnswer?
    repeat' own_packet
  have allocation : Own sp (OwnState sp) (IovecAllocationChoice.read count) := by
    unfold IovecAllocationChoice.read
    repeat' first | with_reducible apply Own.succeeds | with_reducible exact peek | own_packet
  have loop (n : Nat) (xs : List Iovec) : Own sp (OwnState sp) (copyIovecs.loop vector.toNat n xs) := by
    induction n generalizing xs with
    | zero => exact Own.ret _
    | succ n ih =>
      simp only [copyIovecs.loop]
      -- lean-x86: each iovec's length word is access-checked in the caller's space.
      repeat' first
        | with_reducible apply OwnState.read
        | with_reducible apply OwnState.access
        | with_reducible apply Own.space
        | with_reducible apply ih
        | own_packet
  have copied : Own sp (OwnState sp) (copyIovecs vector.toNat count) := by
    unfold copyIovecs
    repeat' first | with_reducible apply loop | own_packet
  unfold importUserIovecs
  repeat' first | with_reducible exact allocation | with_reducible exact copied | own_packet

private theorem ownedPipeVector (sp : AddressSpaceId) (file opened id address count) :
    Own sp (OwnState sp) (Pipe.vector file opened id address count true) := by
  unfold Pipe.vector
  simp only [↓reduceIte]
  apply Own.bind (ownedIovecs sp address count.toNat)
  intro it
  cases it with
  | empty | failed => exact Own.ret _
  | imported v => exact (privconst% ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
      ProvableZdr.Gate.Proof.Sub.IoRetry.GrewWalk.OwnState.pipeWritePass) file opened id v.buffers v.request 0 true

/-- The descriptor checks precede any request for stack growth. The actual
descriptor number is needed to select the calling engine's pipe. -/
theorem writev_pipe_growth {c : Context} {sp : AddressSpaceId} (a : Writev.Arguments)
    (own : OwnState sp c.kernel) (pipes : PipeFd a.descriptor.toNat c.kernel) {sid start count rem}
    (failed : (Writev.execute a).run c = .error (.input (.grewStack sid start count rem))) : sid = sp.val := by
  unfold Writev.execute at failed
  have startFail := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
    ProvableZdr.Gate.Proof.PrefixTransfers.run_get_bind_error) failed
  dsimp only at startFail
  rcases KWalk.run_bind_error startFail with ftBad | ⟨table,c1,ft,spaceTail⟩
  · unfold getFileTable at ftBad
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at ftBad
    split at ftBad <;> cases ftBad
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable ft
  rcases KWalk.run_bind_error spaceTail with spBad | ⟨space,c2,spaceRun,fdTail⟩
  · unfold getAddressSpace at spBad
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at spBad
    split at spBad <;> cases spBad
  rcases KWalk.run_bind_error fdTail with fdBad | ⟨d,c3,fdRun,tail⟩
  · unfold descriptorContext? at fdBad
    repeat' first | cases fdBad | split at fdBad
  have eq := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun)
  cases d with
  | none => cases tail
  | some d =>
    dsimp only at tail
    have number := Transfers.run_descriptorContext fdRun
    obtain ⟨id,pipe⟩ := pipes table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨tested,c4,same,body⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
      ProvableZdr.Gate.Proof.PrefixTransfers.check_no_grew) (Transfers.checkedWriteVector _ _)
      ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
        ProvableZdr.Gate.Proof.PrefixTransfers.checkWriteVector_no_grew) _ _) tail
    cases tested with
    | error => cases body
    | ok access =>
      change (FileOperations.writev d space a.vector a.count access).run c4 = _ at body
      unfold FileOperations.writev at body
      split at body <;> try (rename_i kind; rw [pipe] at kind; contradiction)
      exact (ownedPipeVector sp _ _ _ _ _).grew ((same.trans eq) ▸ own) body

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
