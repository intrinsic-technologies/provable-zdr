import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileState
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRegularRead
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentPipeCreate

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

namespace ParentAction
variable {S : KernelData → Prop}

theorem holds (r : Recorded Bool) (fact : MissingFact) : ParentAction S (r.requireHolds fact) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.holds r fact) ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
    ProvableZdr.Gate.Proof.Files.WriteBufferChecks.holds) r fact)

theorem writeChoice (call : String) (pos : TransferPosition) (k : KernelData) (ctx : WriteTransferContext)
    (md : FileMetadata) (reg : Option (WriteRegularContext k ctx)) : ParentAction S (writeTransferChoice call pos k ctx md reg) :=
  of_noGrowth ((privconst% ProvableZdr.Gate.Proof.Files.WriteActionHandler
    ProvableZdr.Gate.Proof.Files.WriteActions.choice) call pos k ctx md reg) ((privconst%
    ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.select) call pos md reg)

theorem unsealed (call : String) (seals : FileSeals) : ParentAction S (requireUnsealedWrite call seals) :=
  of_noGrowth (Files.WriteActions.unsealed call seals) ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
    ProvableZdr.Gate.Proof.Files.WriteBufferChecks.unsealed) call seals)

theorem beforeSeal (md : FileMetadata) (changed : Bool) : ParentAction S (WriteError.readBeforeSeal md changed) :=
  of_noGrowth (Files.WriteActions.KernelKeeps.before_seal md changed) ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
    ProvableZdr.Gate.Proof.Files.WriteBufferChecks.before_seal) md changed)

end ParentAction

namespace FileState
variable {base k : KernelData}
local notation "Acts" => ParentAction (FileState base)

private theorem before_size (md : FileMetadata) : Acts (WriteError.readBeforeSizeCeiling md) := by
  unfold WriteError.readBeforeSizeCeiling WriteError.read
  repeat' first
    | (unfold LinuxUser.Syscalls.peekError?)
    | (unfold LinuxUser.Syscalls.peekAnswer?)
    | parent_buffer

private theorem limitRefusal (md : FileMetadata) (file : OpenFile) (limit : ResourceLimit) (pos count : Nat) :
    Acts (limitRefusal? md file limit pos count) := by
  unfold limitRefusal? WriteError.readAtFileSizeLimit failAtFileSizeLimit
  repeat' first
    | with_reducible apply before_size
    | with_reducible exact lift ParentState.fileSizeSignal
    | with_reducible apply ParentAction.branch
    | (unfold LinuxUser.Syscalls.peekError?)
    | (unfold LinuxUser.Syscalls.peekAnswer?)
    | parent_buffer

private theorem knownRefusal {ctx : WriteTransferContext} (h : FileState base k) (known : WriteKnownContext k ctx)
    (call : String) (md : FileMetadata) (cred : Credentials) : Acts (known.refusal? call md cred) := by
  unfold WriteKnownContext.refusal? writeRefusal?
  repeat' first
    | with_reducible apply ParentAction.effect _ (h.strip _ _)
    | with_reducible apply limitRefusal
    | with_reducible apply ParentAction.holds
    | with_reducible apply ParentAction.beforeSeal
    | with_reducible apply ParentAction.access (fun st => st.now.caller)
    | with_reducible apply ParentAction.branch
    | parent_buffer

private theorem write_effect {table : FileTable} (h : FileState base k) (ctx : Write.FileTarget.Context k table)
    (ch : Write.FileTarget.Choice k ctx) : FileState base (Write.effect k (.file ctx) ch).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact h
    | exact h.strip _ _
    | exact h.written_offset _ _ _ _ ctx.openFilePresent _
    | exact h.written _ _ _ _
    | split

theorem fileWrite {table : FileTable} (h : FileState base k) (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) : Acts (Write.executeFile d space buffer count) := by
  unfold Write.executeFile
  repeat' first
    | with_reducible apply ParentAction.mapped
    | with_reducible exact ParentAction.effect _ (write_effect h _ _)
    | with_reducible apply ParentAction.device
    | with_reducible apply ParentAction.resourceLimit
    | with_reducible apply ParentAction.writeChoice
    | with_reducible apply ParentAction.unsealed
    | with_reducible apply ParentAction.access (fun st => st.now.caller)
    | with_reducible apply knownRefusal h
    | with_reducible apply limitRefusal
    | with_reducible apply ParentAction.branch
    | (unfold gapOnDirectTransfer)
    | (unfold immutableRefusal?)
    | (unfold WriteError.read)
    | (unfold LinuxUser.Syscalls.peekError?)
    | (unfold LinuxUser.Syscalls.peekAnswer?)
    | parent_buffer

end FileState
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
