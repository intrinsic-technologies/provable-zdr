import ProvableZdr.Gate.Contracts.Reply.HandlerEvents

namespace ProvableZdr.Gate.Contracts.Reply
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files HandlerEvents

private theorem fileChoice (call pos k ctx regular) :
    KeepsEvents (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' handler_event_step

private theorem fileEffect {k : KernelData} {table : FileTable} (ctx : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k ctx) : KeepsEvents (Read.effect k (.file ctx) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first | apply keepEffect | handler_event_step

theorem mapEvents {α β : Type} (f : α → β) {op : SysM α} (frame : KeepsEvents op) : KeepsEvents (f <$> op) := by
  intro ctx v last ran
  rw [StateT.run_map] at ran
  cases body : op.run ctx with
  | error stop => rw [body] at ran; contradiction
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [body] at ran
    cases ran
    exact frame body

/-- Reading a regular file copies bytes into a user buffer and advances the file offset without emitting an event. -/
theorem fileReadEvents {k : KernelData} {tab : FileTable} (fd : DescriptorContext k tab) (space buf count) :
    KeepsEvents (Read.executeFile fd space buf count) := by
  have gap (call md) : KeepsEvents (gapOnDeviceNodeOrDevtmpfsFile call md) := by
    unfold gapOnDeviceNodeOrDevtmpfsFile
    repeat' handler_event_step
  have direct (call) (file : FileContext k tab) : KeepsEvents (gapOnDirectTransfer call file) := by
    unfold gapOnDirectTransfer
    repeat' handler_event_step
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | apply fileChoice
    | apply fileEffect
    | apply mapEvents
    | apply gap
    | apply direct
    | apply keepAccess
    | handler_event_step

end ProvableZdr.Gate.Contracts.Reply
