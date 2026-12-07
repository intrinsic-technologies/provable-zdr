import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBuffers
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

namespace ParentAction
variable {S : KernelData → Prop}

theorem mapped {α β : Type} (f : α → β) {op : SysM α} (held : ParentAction S op) : ParentAction S (f <$> op) := by
  constructor
  · intro c last out h ran
    rw [StateT.run_map] at ran
    cases one : op.run c with
    | error => rw [one] at ran; cases ran
    | ok pair => obtain ⟨v,mid⟩ := pair; rw [one] at ran; cases ran; exact held.ok h one
  · intro c id start n rem h fail
    rw [StateT.run_map] at fail
    cases one : op.run c with
    | error e => rw [one] at fail; cases fail; exact held.grew h one
    | ok pair => rw [one] at fail; cases pair; cases fail

theorem device (call : String) (md : FileMetadata) : ParentAction S (gapOnDeviceNodeOrDevtmpfsFile call md) :=
  of_noGrowth (Files.WriteActions.device call md) ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
    ProvableZdr.Gate.Proof.Files.WriteBufferChecks.device) call md)

theorem readChoice (call : String) (where_ : TransferPosition) (k : KernelData) (ctx : ReadTransferContext)
    (regular : Option (ReadRegularContext k ctx)) : ParentAction S (readTransferChoice call where_ k ctx regular) := by
  unfold readTransferChoice
  repeat' first | with_reducible apply branch | parent_buffer

end ParentAction

namespace ParentState
variable {base k : KernelData}
local notation "Acts" => ParentAction (ParentState base)

theorem offset (h : ParentState base k) {id file} (found : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    ParentState base (k.setOpenFileOffset id file n) :=
  h.tables (u := k.setOpenFileOffset id file n) (free := VM.noKvm_setOpenFileOffset h.free id file n (h.free.files id file found))

private theorem offset_copy {u addr bytes id file} (h : ParentState base k)
    (found : k.openFiles.openFiles.get? id = some file) (copied : k.copyToUser addr bytes = some u) (n : Nat) :
    ParentState base (u.setOpenFileOffset id file n) := by
  apply (h.copy copied).offset _ n
  cases Procs.MemoryFrame.copy copied
  exact found

private theorem fileReadEffect {table : FileTable} (h : ParentState base k) (ctx : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k ctx) : Acts (Read.effect k (.file ctx) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply ParentAction.effect; exact offset_copy h ctx.openFilePresent (by assumption) _)
    | (apply ParentAction.effect; exact h.copy (by assumption))
    | (apply ParentAction.stop; intro _ _ _ _; nofun)
    | parent_buffer

theorem fileRead {table : FileTable} (h : ParentState base k) (d : DescriptorContext k table)
    (sp : AddressSpace) (buf count : BitVec 64) : Acts (Read.executeFile d sp buf count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply ParentAction.mapped
    | with_reducible apply fileReadEffect h
    | with_reducible apply ParentAction.device
    | with_reducible apply ParentAction.readChoice
    | with_reducible apply access
    | with_reducible apply ParentAction.branch
    | (unfold gapOnDirectTransfer)
    | parent_buffer

end ParentState
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
