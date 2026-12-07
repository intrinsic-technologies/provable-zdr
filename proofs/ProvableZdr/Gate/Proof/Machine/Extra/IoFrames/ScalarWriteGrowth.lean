import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarWriteBody

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Sub.IoRetry.GrewWalk

private theorem socketSendGrowth {c : Context} {sp : AddressSpaceId} (own : OwnState sp c.kernel)
    (it : SocketTransfer) {addressed : Bool} {sid start count rem}
    (run : (Socket.Transfer.send it addressed).run c = .error (.input (.grewStack sid start count rem))) :
    sid = sp.val := by
  unfold Socket.Transfer.send at run
  rcases KWalk.run_bind_error run with bad | ⟨⟨id,sock⟩,mid,held,tail⟩
  · have initial : Own sp (OwnState sp) (Socket.heldSocket it.file) := by
      unfold Socket.heldSocket
      repeat' first | (apply Own.stop; intro _ _ _ _; nofun) | own_packet
    exact initial.grew own bad
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol own.sockets held
  dsimp only at tail
  -- lean-x86: no policy-error answer; an addressed or flagged send is a gap.
  try simp only [kind] at tail
  refine Own.grew (S := OwnState sp) (op := _) ?_ own tail
  repeat' first | with_reducible apply OwnState.socketSend | own_buffer | (apply Own.stop; intro _ _ _ _; nofun)

private theorem writeOpsGrowth {k table sp} (d : DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64)
    (access : WriteBuffer d buf.toNat count.toNat) (plain : Transfers.TransferTarget d.openFile.target)
    (regular : ∀ i, d.openFile.target ≠ .file i) (source : OwnState sp k) {c : Context} (now : OwnState sp c.kernel) {sid start n rem}
    (ran : (FileOperations.write d space buf count access).run c = .error (.input (.grewStack sid start n rem))) :
    sid = sp.val := by
  unfold FileOperations.write at ran
  split at ran
  all_goals first
    | exact (regular _ (by assumption)).elim
    | exact ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarGrowth
        ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.pipeWriteOwn) sp _ _ _ _ _).grew now ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | (cases ran; done)
    | skip
  case h_5 drv tag =>
    cases drv <;> simp only [DriverFile.write?] at ran <;> cases ran
  case h_6 id tag => exact socketSendGrowth now _ ran

theorem write_nonfile_growth {c : Context} {sp : AddressSpaceId} (a : Write.Arguments)
    (own : OwnState sp c.kernel) {sid : Option SocketId} (targets : ScalarTargets a.descriptor.toNat sid c.kernel) (other : Quiet.Handlers.NoFileFd a.descriptor.toNat c.kernel) {sid start count rem}
    (failed : (Write.execute a).run c = .error (.input (.grewStack sid start count rem))) : sid = sp.val := by
  unfold Write.execute at failed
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
    have kind := targets table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    have noFile := other table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨checked,c4,unchanged,body⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
      ProvableZdr.Gate.Proof.PrefixTransfers.check_no_grew) (Transfers.checkedWrite _ _ _ _)
      ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
        ProvableZdr.Gate.Proof.PrefixTransfers.checkWrite_no_grew) _ _ _ _) tail
    have now : OwnState sp c4.kernel := (unchanged.trans eq) ▸ own
    cases checked with
    | error => cases body
    | ok access =>
      change (FileOperations.write d space a.buffer a.count access).run c4 = _ at body
      exact writeOpsGrowth d _ _ _ access kind.1 noFile.1 own now body

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
