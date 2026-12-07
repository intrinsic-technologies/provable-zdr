import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadBody
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadvGrowth

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Sub.IoRetry.GrewWalk

private abbrev OwnScalar (sp : AddressSpaceId) {α : Type} (op : SysM α) := Own sp (OwnState sp) op

private theorem choose {sp : AddressSpaceId} (name position k context regular) :
    OwnScalar sp (readTransferChoice name position k context regular) := by
  unfold readTransferChoice
  repeat' own_packet

private theorem returning {sp k} (h : OwnState sp k) (v : BitVec 64) :
    OwnScalar sp (applyEffect (Effect.returning v k)) :=
  Own.bind (Own.put h) (fun _ => Own.ret _)

private theorem copyOffset {sp : AddressSpaceId} {k u : KernelData} (source : OwnState sp k) {addr bytes}
    (stored : k.copyToUser addr bytes = some u) (id f n) : OwnState sp (u.setOpenFileOffset id f n) := by
  have saved := source.copy stored
  exact saved.tables rfl rfl ⟨saved.ready.root,saved.ready.init,saved.ready.actions⟩ saved.sockets

private theorem regularEffect {sp k table} (source : OwnState sp k) (file : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k file) : OwnScalar sp (Outcome.returns <$> Read.effect k (.file file) choice) := by
  refine Own.bind ?_ (fun _ => Own.ret _)
  unfold Read.effect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  cases choice
  all_goals repeat' first
    | exact returning (copyOffset source (by assumption) _ _ _) _
    | exact returning (source.copy (by assumption)) _
    | (apply Own.stop; intro _ _ _ _; nofun)
    | own_packet

private theorem regularReadOwn {sp k table} (source : OwnState sp k)
    (d : DescriptorContext k table) (space buf count) : OwnScalar sp (Read.executeFile d space buf count) := by
  have device (name md) : OwnScalar sp (gapOnDeviceNodeOrDevtmpfsFile name md) := by
    unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
    repeat' own_packet
  -- lean-x86: the `O_DIRECT` gap check only reads the description.
  have direct {k' table'} (call) (file : FileContext k' table') : OwnScalar sp (gapOnDirectTransfer call file) := by
    unfold gapOnDirectTransfer
    repeat' own_packet
  unfold Read.executeFile
  repeat' first
    | with_reducible apply device
    | with_reducible apply direct
    | (unfold ReadRegularContext.checkDestination; apply OwnState.access)
    | with_reducible apply OwnState.access
    | with_reducible apply choose
    | with_reducible apply regularEffect source
    | own_packet

private theorem pipeReadOwn (sp : AddressSpaceId) (f opened id buf count) :
    OwnScalar sp (Pipe.read f opened id buf count) := by
  unfold Pipe.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
        ProvableZdr.Gate.Proof.Sub.IoRetry.GrewWalk.OwnState.pipeOf)
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
        ProvableZdr.Gate.Proof.Sub.IoRetry.GrewWalk.OwnState.pipeReadPass)
    | own_buffer

private theorem pipeWriteOwn (sp : AddressSpaceId) (f opened id buf count) :
    OwnScalar sp (Pipe.write f opened id buf count) := by
  unfold Pipe.write
  dsimp only
  split
  · exact Own.ret _
  · exact (privconst% ProvableZdr.Gate.Proof.Sub.IoRetry.GrewOwn
    ProvableZdr.Gate.Proof.Sub.IoRetry.GrewWalk.OwnState.pipeWritePass) _ _ _ _ _ _ _

theorem write_pipe_growth {c : Context} {sp : AddressSpaceId} (a : Write.Arguments)
    (own : OwnState sp c.kernel) (pipes : PipeFd a.descriptor.toNat c.kernel) {sid start count rem}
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
    obtain ⟨id,pipe⟩ := pipes table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨tested,c4,same,body⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
      ProvableZdr.Gate.Proof.PrefixTransfers.check_no_grew) (Transfers.checkedWrite _ _ _ _)
      ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
        ProvableZdr.Gate.Proof.PrefixTransfers.checkWrite_no_grew) _ _ _ _) tail
    cases tested with
    | error => cases body
    | ok access =>
      change (FileOperations.write d space a.buffer a.count access).run c4 = _ at body
      unfold FileOperations.write at body
      split at body <;> try (rename_i kind; rw [pipe] at kind; contradiction)
      exact (pipeWriteOwn sp _ _ _ _ _).grew ((same.trans eq) ▸ own) body

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
