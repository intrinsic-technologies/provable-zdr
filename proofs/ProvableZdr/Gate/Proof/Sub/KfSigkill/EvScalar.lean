import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvBase
import ProvableZdr.Gate.Contracts.Reply.TransferEvents
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange

/-! # Scalar handlers keep the events

`lseek` (8), `mprotect`/`munmap`/`brk` (10/11/12), `pause` (34), `setresuid`/`setresgid` (117/119,
the main proof's `CredentialFrame.dispatch_events`), `set_tid_address` (218), `prlimit64` (302), `arch_prctl`
(158, the main proof's `Procs.arch_result`) and `socket` (41): walks of `KeepsEvents`, with the leaves of the
The main proof's `SetterFrame` walks (`ProcFrames.lean`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

theorem keepBranch (c : Prop) [Decidable c] {α : Type} {yes no : SysM α} (left : KeepsEvents yes)
    (right : KeepsEvents no) : KeepsEvents (if c then yes else no) := by
  split <;> assumption

theorem keepMap {α β : Type} (f : α → β) {a : SysM α} (h : KeepsEvents a) : KeepsEvents (f <$> a) := by
  intro c v last ran
  rw [StateT.run_map] at ran
  cases r : a.run c with
  | error err => rw [r] at ran; cases ran
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [r] at ran; cases ran; exact h r

/-- The structural and leaf steps of a `KeepsEvents` walk. -/
macro "keep_walk" : tactic => `(tactic| first
  | with_reducible apply keepAccess
  | with_reducible apply keepSpace
  | with_reducible apply keepShort
  | with_reducible apply keepWrite
  | with_reducible apply keepEffect
  | with_reducible apply keepStack
  | with_reducible apply keepGrowing
  | with_reducible apply Contracts.Reply.TransferEvents.blocking
  | with_reducible apply Contracts.Reply.TransferEvents.counted
  | with_reducible apply Contracts.Reply.TransferEvents.keepForIn
  | (unfold getCurrentTask)
  | (unfold getCurrent)
  | (unfold getProcess)
  | (unfold getFileTable)
  | (unfold getFsContext)
  | (unfold getAddressSpace)
  | (unfold getSyscallEntry)
  | (unfold modifyKernel)
  | (unfold setKernel)
  | (unfold modifyCurrentTask)
  | (unfold LinuxUser.Syscalls.Files.descriptorContext?)
  | (unfold LinuxUser.Syscalls.Files.fileContext?)
  | (unfold LinuxUser.Syscalls.Files.retainCapacity)
  | (unfold LinuxUser.Syscalls.Files.DescriptorReservationChoice.read)
  | (unfold readErrorAnswer?)
  | (unfold Recorded.require)
  | (unfold Recorded.requireHolds)
  | (unfold liftRequire)
  | (unfold readSucceedsOr)
  | (unfold LinuxUser.Syscalls.Files.resourceLimit)
  | (unfold readUserBytes)
  | (unfold LinuxUser.Syscalls.Files.deviceNodeGap)
  | with_reducible apply keepPure
  | with_reducible apply keepThrow
  | with_reducible exact keepGet
  | with_reducible exact keepAnswer
  | (with_reducible apply keepModify; intro; rfl)
  | with_reducible apply keepBranch
  | with_reducible refine keepBind ?_ (fun _ => ?_)
  | with_reducible apply keepMap
  | (dsimp only)
  | split)

/-! ## lseek -/

section Seek
open LinuxUser.Syscalls.Files

private theorem seekRoute {k : KernelData} {table : FileTable} (desc : DescriptorContext k table) {op}
    (method : FileOperations.llseekRoute desc = .method op) : KeepsEvents op := by
  unfold FileOperations.llseekRoute at method
  split at method <;> try contradiction
  · cases method
    unfold DriverFile.llseek
    repeat' keep_walk
  · split at method <;> contradiction

private theorem seekChoice {table} (k : KernelData) (ctx : Lseek.SearchContext k table) (w) :
    KeepsEvents (Lseek.Choice.read k ctx w) := by
  cases w <;> unfold Lseek.Choice.read
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readData))))
    repeat' keep_walk
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readHole))))
    repeat' keep_walk

private theorem seekSearch {k : KernelData} {table} (file : FileContext k table) (args w) : KeepsEvents
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.executeSearch) k file args w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
  repeat' first
    | with_reducible apply seekChoice
    | keep_walk

private theorem seekBasic {k : KernelData} {table : FileTable} (desc : DescriptorContext k table)
    (bounds base displacement) : KeepsEvents
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekBasic) k desc bounds base displacement) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
  repeat' keep_walk

private theorem seekMetadata (file : FileMetadata) : KeepsEvents (gapOnDeviceNodeOrDevtmpfsFile "lseek" file) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile
  repeat' keep_walk

set_option maxHeartbeats 2000000 in
private theorem seekBody (args : Lseek.Arguments) : KeepsEvents (Lseek.execute args) := by
  unfold Lseek.execute
  repeat' first
    | (rename_i method; exact seekRoute _ method)
    | with_reducible apply seekMetadata
    | with_reducible apply seekSearch
    | with_reducible apply seekBasic
    | keep_walk

theorem lseek_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 8 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw => Lseek.execute (Lseek.Arguments.decode raw)) rfl
    (EvSafe.returning _ _ (EvSafe.keeps (seekBody _))) ran

end Seek

/-! ## mprotect, munmap, brk -/

section Memory
open LinuxUser.Syscalls.Memory

private theorem protectBody (args) : KeepsEvents (Mprotect.execute args) := by
  unfold Mprotect.execute
  repeat' first
    | (unfold RangeChoice.read)
    | keep_walk

private theorem unmapBody (args) : KeepsEvents (Munmap.execute args) := by
  unfold Munmap.execute
  repeat' first
    | (unfold Munmap.Choice.read)
    | keep_walk

set_option maxHeartbeats 2000000 in
private theorem brkBody (args) : KeepsEvents (Brk.execute args) := by
  unfold Brk.execute
  repeat' first
    | (unfold Brk.Choice.read)
    | keep_walk

theorem memory_ev {k : KernelData} {nr raw answers cpu r} (family : nr = 10 ∨ nr = 11 ∨ nr = 12)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : NoExits r.events := by
  rcases family with rfl | rfl | rfl
  · exact execute_noExits (handler := Handler.returning fun a => Mprotect.execute (Mprotect.Arguments.decode a)) rfl
      (EvSafe.returning _ _ (EvSafe.keeps (protectBody _))) ran
  · exact execute_noExits (handler := Handler.returning fun a => Munmap.execute (Munmap.Arguments.decode a)) rfl
      (EvSafe.returning _ _ (EvSafe.keeps (unmapBody _))) ran
  · exact execute_noExits (handler := Handler.returning fun a => Brk.execute (Brk.Arguments.decode a)) rfl
      (EvSafe.returning _ _ (EvSafe.keeps (brkBody _))) ran

end Memory

/-! ## pause, set_tid_address, prlimit64, socket -/

theorem pause_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 34 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := fun _ => Pause.execute) rfl
    (EvSafe.keeps (by unfold Pause.execute; exact Contracts.Reply.TransferEvents.blocking _)) ran

theorem setTid_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 218 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw => SetTidAddress.execute raw.arg1) rfl
    (EvSafe.returning _ _ (EvSafe.keeps (by unfold SetTidAddress.execute; repeat' keep_walk))) ran

set_option maxHeartbeats 2000000 in
private theorem limitBody (args : Prlimit64.Arguments) : KeepsEvents (Prlimit64.execute args) := by
  unfold Prlimit64.execute
  repeat' first
    | (unfold Prlimit64.Choice.read)
    | (unfold Prlimit64.storePair)
    | keep_walk

theorem prlimit_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 302 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw =>
      growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))) rfl
    (EvSafe.returning _ _ (EvSafe.growing (EvSafe.keeps (limitBody _)))) ran

theorem credential_ev {k : KernelData} {nr raw answers cpu r} (number : nr = 117 ∨ nr = 119) (safe : VM.NoKvm k)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : NoExits r.events := by
  rw [CredentialFrame.dispatch_events number safe ran]
  exact NoExits.nil

theorem arch_ev {s : KernelState} {tid answers cpu r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers cpu = .ok r) : NoExits r.events := by
  obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call number ran <;> exact NoExits.nil

section Socket
open LinuxUser.Syscalls.Socket.Create

set_option maxHeartbeats 2000000 in
private theorem socketBody (a : Arguments) : KeepsEvents (Socket.Create.execute a) := by
  unfold Socket.Create.execute
  repeat' first
    | (unfold sockCreate)
    | (unfold readErrorAnswerOrGap?)
    | (unfold noAnswerLeft)
    | with_reducible apply keepDiscard
    | keep_walk

theorem socket_ev {k : KernelData} {raw answers cpu r} (ran : Syscalls.execute k 41 raw answers cpu = .ok r) :
    NoExits r.events :=
  execute_noExits (handler := Handler.returning fun raw => Socket.Create.execute (Arguments.decode raw)) rfl
    (EvSafe.returning _ _ (EvSafe.keeps (socketBody _))) ran

end Socket

end ProvableZdr.Gate.Proof.KfSigkill
