import ProvableZdr.Gate.Proof.Machine.ProcessOpenFiles

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk
open ProvableZdr.Gate.Proof.Files.WriteActions

namespace Seek

private theorem route {k : KernelData} {table : FileTable} (d : DescriptorContext k table) {op}
    (method : FileOperations.llseekRoute d = .method op) : Reads op := by
  unfold FileOperations.llseekRoute at method
  split at method <;> try contradiction
  · cases method
    unfold DriverFile.llseek
    repeat' reads_step
  · split at method <;> contradiction

private theorem choice {table} (k : KernelData) (c : Lseek.SearchContext k table) (w) :
    Reads (Lseek.Choice.read k c w) := by
  cases w <;> unfold Lseek.Choice.read
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readData))))
    repeat' reads_step
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readHole))))
    repeat' reads_step

private theorem metadata (file : FileMetadata) : Reads (gapOnDeviceNodeOrDevtmpfsFile "lseek" file) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' reads_step

section
variable {S : KernelData → Prop}
variable (update : ∀ {k : KernelData} {id file}, S k → k.openFiles.openFiles.get? id = some file →
  ∀ n : Nat, S (k.setOpenFileOffset id file n))
include update

private theorem offset {k table} (d : DescriptorContext k table) (n : Nat) (h : S k) :
    KernelKeeps S (applyEffect ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekResult)
      k d n)) := KernelKeeps.effect (update h d.openFilePresent n)

local macro "seek_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact action_read Reads.table
  | with_reducible apply action_read (Reads.descriptor ..)
  | with_reducible apply action_read (metadata _)
  | with_reducible apply action_read (choice ..)
  | with_reducible apply KernelKeeps.required
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem basic {k table} (d : DescriptorContext k table) (bounds base delta)
    (h : S k) : KernelKeeps S ((privconst% LinuxUser.Syscalls.Files.Lseek
      LinuxUser.Syscalls.Files.Lseek.seekBasic) k d bounds base delta) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
  repeat' first | exact offset update d _ h | exact KernelKeeps.effect h | seek_step

private theorem result {k table} (c : Lseek.SearchContext k table) {w}
    (picked : Lseek.Choice k c w) (h : S k) :
    KernelKeeps S (applyEffect (Lseek.effect k c picked)) := by
  cases picked <;> first | exact KernelKeeps.effect h | exact offset update c.toFileContext.toDescriptorContext _ h

private theorem search {k table} (file : FileContext k table) (args w) (h : S k) :
    KernelKeeps S ((privconst% LinuxUser.Syscalls.Files.Lseek
      LinuxUser.Syscalls.Files.Lseek.executeSearch) k file args w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
  unfold deviceNodeGap
  repeat' first | exact result update _ _ h | seek_step

set_option maxHeartbeats 1500000 in
theorem body_preserves (args : Lseek.Arguments) : KernelKeeps S (Lseek.execute args) := by
  unfold Lseek.execute deviceNodeGap
  repeat' first
    | with_reducible exact action_read (route _ (by assumption))
    | with_reducible apply search update _ _ _ (by assumption)
    | with_reducible apply basic update _ _ _ _ (by assumption)
    | with_reducible apply offset update _ _ (by assumption)
    | exact KernelKeeps.effect (by assumption)
    | with_reducible refine action_inspect _ (fun _ h => ?_)
    | seek_step

end

theorem body (child : Option Tid) (args : Lseek.Arguments) : StateAction child (Lseek.execute args) :=
  body_preserves (fun h hit n => HandlerState.offset h hit n) args

end Seek

/-- The file position is the only persistent change made by an accepted lseek. -/
theorem seek_completed {s u : KernelState} {child tid raw answers r es}
    (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 8 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  exact Handles.dispatch (handler := Handler.returning fun raw => Lseek.execute (Lseek.Arguments.decode raw))
    (HandlerState.of_machine mi old) rfl (Handles.returning (Seek.body child _)) ran

end ProvableZdr.Gate.Proof.Procs
