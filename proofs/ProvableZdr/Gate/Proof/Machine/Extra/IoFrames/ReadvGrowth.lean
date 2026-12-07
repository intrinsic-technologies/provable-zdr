import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadvBody
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeGrowth
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Sub.IoRetry.GrewWalk

private abbrev OwnRead (sp : AddressSpaceId) {α : Type} (op : SysM α) := Own sp (OwnState sp) op

private theorem iovecAccess (sp : AddressSpaceId) (bufs : List Iovec) (n : Nat) :
    OwnRead sp (checkIovecsAccess .write bufs n) := by
  induction bufs generalizing n with
  | nil => exact Own.ret _
  | cons b rest ih =>
    cases n with
    | zero => exact Own.ret _
    | succ n => exact Own.bind (OwnState.access _ _ _) (fun _ => ih _)

private theorem chose {sp : AddressSpaceId} (k : KernelData) {table} (file : Readv.Context k table) (regular) :
    OwnRead sp (Readv.Choice.read k file regular) := by
  unfold Readv.Choice.read
  repeat' own_packet

private theorem preserveCopy {sp : AddressSpaceId} {k u : KernelData} (source : OwnState sp k) {bs bytes}
    (stored : writeIovecBytes k bs bytes = some u) : OwnState sp u :=
  source.of_frame (Procs.MemoryFrame.iovecs stored)

private theorem preservedOffset {sp : AddressSpaceId} {k u : KernelData} (source : OwnState sp k) {bs bytes}
    (stored : writeIovecBytes k bs bytes = some u) (id f n) : OwnState sp (u.setOpenFileOffset id f n) := by
  have saved := preserveCopy source stored
  exact saved.tables rfl rfl ⟨saved.ready.root,saved.ready.init,saved.ready.actions⟩ saved.sockets

private theorem returning {sp k} (h : OwnState sp k) (v : BitVec 64) :
    OwnRead sp (applyEffect (Effect.returning v k)) :=
  Own.bind (Own.put h) (fun _ => Own.ret _)

private theorem resultEffect {sp k table} (source : OwnState sp k) (file : Readv.Context k table)
    (choice : Readv.Choice k file) : OwnRead sp (Readv.effect k file choice) := by
  unfold Readv.effect
  cases choice
  all_goals repeat' first
    | exact returning (preservedOffset source (by assumption) _ _ _) _
    | exact returning (preserveCopy source (by assumption)) _
    | (apply Own.stop; intro _ _ _ _; nofun)
    | own_packet

private theorem regularReadvOwn {sp k table} (source : OwnState sp k)
    (d : DescriptorContext k table) (space vector count) : OwnRead sp (Readv.executeFile d space vector count) := by
  have device (name md) : OwnRead sp (gapOnDeviceNodeOrDevtmpfsFile name md) := by
    unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
    repeat' own_packet
  -- lean-x86: the `O_DIRECT` gap check only reads the description.
  have direct {k' table'} (call) (file : FileContext k' table') : OwnRead sp (gapOnDirectTransfer call file) := by
    unfold gapOnDirectTransfer
    repeat' own_packet
  unfold Readv.executeFile
  repeat' first
    | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeGrowth
        ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ownedIovecs) _ _ _
    | with_reducible apply device
    | with_reducible apply direct
    | (unfold ReadIovecRegularContext.checkDestination; apply iovecAccess)
    | with_reducible apply chose
    | with_reducible apply resultEffect source
    | own_packet

private theorem pipeVectorReadOwn (sp : AddressSpaceId) (f opened id v n) :
    OwnRead sp (Pipe.vector f opened id v n false) := by
  unfold Pipe.vector
  apply Own.bind ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeGrowth
    ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ownedIovecs) _ _ _)
  rintro (_ | _ | iter)
  all_goals first | exact Own.ret _ | skip
  simp only [Bool.false_eq_true, ↓reduceIte]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
        ProvableZdr.Gate.Proof.Sub.IoRetry.GrewWalk.OwnState.pipeOf)
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
        ProvableZdr.Gate.Proof.Sub.IoRetry.GrewWalk.OwnState.pipeReadPass)
    | own_buffer

theorem readv_growth {c : Context} {sp : AddressSpaceId} (a : Readv.Arguments)
    (own : OwnState sp c.kernel) (targets : ReadFd a.descriptor.toNat c.kernel) {sid start count rem}
    (failed : (Readv.execute a).run c = .error (.input (.grewStack sid start count rem))) : sid = sp.val := by
  unfold Readv.execute at failed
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
    obtain ⟨checked,c4,unchanged,body⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
      ProvableZdr.Gate.Proof.PrefixTransfers.check_no_grew) (Transfers.checkedReadVector _ _)
      ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
        ProvableZdr.Gate.Proof.PrefixTransfers.checkReadVector_no_grew) _ _) tail
    have now : OwnState sp c4.kernel := (unchanged.trans eq) ▸ own
    cases checked with
    | error => cases body
    | ok _ =>
      change (FileOperations.readv d space a.vector a.count).run c4 = _ at body
      unfold FileOperations.readv at body
      rcases kind with ⟨id,pipe⟩ | ⟨ino,file⟩
      · rw [pipe] at body
        exact (pipeVectorReadOwn sp _ _ _ _ _).grew now body
      · rw [file] at body
        have mapped : OwnRead sp (Outcome.returns <$> Readv.executeFile d space a.vector a.count) :=
          Own.bind (regularReadvOwn own _ _ _ _) (fun _ => Own.ret _)
        exact mapped.grew now body

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
