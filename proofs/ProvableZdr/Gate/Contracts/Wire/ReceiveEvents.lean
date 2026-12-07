import ProvableZdr.Gate.Contracts.Wire.ReceiveResult

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Socket LinuxUser.Syscalls LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message

private abbrev KeepsEvents {α : Type} (op : SysM α) :=
  ∀ {ctx last value}, op.run ctx = .ok (value,last) → last.events = ctx.events

private theorem keepBind {α β} {a : SysM α} {f : α → SysM β} (first : KeepsEvents a)
    (rest : ∀ x, KeepsEvents (f x)) : KeepsEvents (a >>= f) := by
  intro ctx last v ran
  obtain ⟨x,mid,left,right⟩ := Attempt.run_bind_ok ran
  exact (rest x right).trans (first left)

private theorem keepLoop {α β} (items : List α) (initial : β) (f : α → β → SysM (ForInStep β))
    (body : ∀ x y, KeepsEvents (f x y)) : KeepsEvents (forIn items initial f) := by
  induction items generalizing initial with
  | nil => rintro _ _ _ ⟨⟩; rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply keepBind (body _ _)
    rintro (v | v)
    · rintro _ _ _ ⟨⟩; rfl
    · exact ih v

private theorem keepAnswer : KeepsEvents readAnswer := by
  rintro ⟨k,ans,es,failed,cpu⟩ last v ran
  cases ans <;> cases ran; rfl

local macro "event_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | with_reducible exact keepAnswer
  | (solve | rintro _ _ _ ⟨⟩; rfl)
  | (solve | rintro _ _ _ ⟨⟩)
  | with_reducible refine keepBind ?_ (fun _ => ?_)
  | split)

private theorem keepSucceeded (err) : KeepsEvents (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' event_step

private theorem keepAccess (kind addr n) : KeepsEvents (checkUserAccess kind addr n) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first | with_reducible apply keepSucceeded | event_step

private theorem keepShort (n bound) : KeepsEvents (checkShortCopyFault n bound) := by
  unfold checkShortCopyFault; repeat' event_step

private theorem keepSpace : KeepsEvents getAddressSpace := by
  unfold getAddressSpace; repeat' event_step

private theorem keepEnd (addr bytes n range) : KeepsEvents (writeUserBytesEnd addr bytes n range) := by
  unfold writeUserBytesEnd
  repeat' first
    | with_reducible apply keepAccess
    | with_reducible apply keepShort
    | with_reducible exact keepSpace
    | event_step

private theorem keepScatter (buffers bytes count) :
    KeepsEvents (Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold Syscalls.Files.scatterWithCount
  repeat' first
    | with_reducible apply keepEnd
    | with_reducible refine keepLoop _ _ _ (fun _ _ => ?_)
    | event_step

private theorem keepCount : KeepsEvents readCount := by
  unfold readCount; repeat' first | with_reducible exact keepAnswer | event_step

private theorem keepTask : KeepsEvents getCurrentTask := by
  unfold getCurrentTask; repeat' event_step

private theorem keepBlock (w : Wait) : KeepsEvents (block w) := by
  unfold block getSyscallEntry modifyCurrentTask getCurrent
  repeat' first | with_reducible exact keepTask | event_step

private theorem keepHeld (file) : KeepsEvents (vsockHeld file) := by
  unfold vsockHeld heldSocket; repeat' event_step

private theorem keepWait (it reason) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it reason) := by
  change KeepsEvents (if it.flags &&& MSG_DONTWAIT != 0 then pure _ else getCurrentTask >>= _)
  repeat' first | with_reducible apply keepBlock | with_reducible exact keepTask | event_step

/-- Every accepted VSOCK receive preserves the complete event list. The receive may update user
memory and the socket queue, even when its copy faults. -/
theorem receive_events (it resuming) {ctx last out}
    (ran : (Vsock.receive it resuming).run ctx = .ok (out,last)) : last.events = ctx.events := by
  suffices keeps : KeepsEvents (Vsock.receive it resuming) from keeps ran
  unfold Vsock.receive
  repeat' first
    | with_reducible apply keepHeld
    | with_reducible apply keepWait
    | with_reducible apply keepScatter
    | with_reducible exact keepCount
    | event_step

/-- Interrupt processing on a resumed read also preserves all pending events. -/
theorem resume_receive_events (it interrupt) {ctx last out}
    (ran : (Vsock.resumeTransfer it false interrupt).run ctx = .ok (out,last)) : last.events = ctx.events := by
  suffices keeps : KeepsEvents (Vsock.resumeTransfer it false interrupt) from keeps ran
  unfold Vsock.resumeTransfer
  simp only [Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible apply keepHeld
    | with_reducible exact keepTask
    | exact fun h => receive_events _ _ h
    | event_step

end ProvableZdr.Gate.Contracts.Wire
