import ProvableZdr.Gate.Contracts.Reply.ReleaseEvents
import ProvableZdr.Gate.Proof.Files.CloseHistory

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files HandlerEvents

/-- A close can append notifications. It cannot append a data packet. -/
private theorem closeEffect {k t tab fd choice} {out : Effect} {added}
    (ran : Close.effectE k t (table := tab) fd choice = .ok (out,added)) : NoStreams added := by
  cases choice
  obtain ⟨_,_,released⟩ := (privconst% ProvableZdr.Gate.Proof.Files.SocketClose
    ProvableZdr.Gate.Proof.Files.close_effect_release) ran
  exact release_no_stream released

private theorem closeBody {ctx v last} (args : Close.Arguments)
    (body : (Close.execute args).run ctx = .ok (v,last)) (before : NoStreams ctx.events) : NoStreams last.events := by
  have table : KeepsEvents getFileTable := by unfold getFileTable; repeat' handler_event_step
  have task : KeepsEvents getCurrentTask := by unfold getCurrentTask; repeat' handler_event_step
  have descriptor (k t n) : KeepsEvents (descriptorContext? k t n) := by
    unfold descriptorContext?
    repeat' handler_event_step
  have choice : KeepsEvents Close.Choice.read := by unfold Close.Choice.read; repeat' handler_event_step
  rw [Close.execute_eq] at body; unfold Close.executeE at body
  obtain ⟨_,_,start,body⟩ := Attempt.run_bind_ok body
  cases start
  obtain ⟨ft,c1,gotTable,body⟩ := Attempt.run_bind_ok body
  obtain ⟨d,c2,gotDescriptor,body⟩ := Attempt.run_bind_ok body
  have prior : NoStreams c2.events := (descriptor _ _ _ gotDescriptor).trans (table gotTable) ▸ before
  cases d with
  | none => cases body; exact prior
  | some fd =>
    obtain ⟨caller,c3,gotTask,body⟩ := Attempt.run_bind_ok body
    dsimp only at body
    split at body <;> try contradiction
    obtain ⟨ch,c4,gotChoice,body⟩ := Attempt.run_bind_ok body
    have old : NoStreams c4.events := (choice gotChoice).trans (task gotTask) ▸ prior
    cases effect : Close.effectE ctx.kernel caller fd ch with
    | error stop =>
      simp [effect,liftM,monadLift,MonadLift.monadLift,StateT.lift,StateT.run,StateT.bind,bind,Except.bind] at body
    | ok pair =>
      obtain ⟨out,notes⟩ := pair
      simp [effect,liftM,monadLift,MonadLift.monadLift,StateT.lift,StateT.run,StateT.bind,bind,Except.bind,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,applyEffect,setKernel,pure,StateT.pure,Except.pure] at body
      obtain ⟨_,rfl⟩ := body
      exact old.append (closeEffect effect)

theorem close_reply_no_stream {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w) (sockets : OnlyVsockSockets s.external)
    (ran : Syscalls.execute s.external 3 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : NoStreams es := by
  have route : catalog.lookup 3 = some (Handler.returning fun raw => Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v,last,_,post,body,returned,sweep,final⟩ := Proof.Files.dispatch_return route ran
  have tasks := (Proof.Files.close_dispatch_tables sockets ran).2.1
  have empty := (Cleanup.completed_reply_value returned (fun _ got => inv.endpoint.pid1Quiet.not_pending
    (by simpa only [KernelData.task?,tasks] using got)) done_).2.2.1
  obtain ⟨terminal,run,logged⟩ := Cleanup.OpenEvents.dispatch_outcome_events route ran
  rw [show (Handler.returning (fun raw => Close.execute (Close.Arguments.decode raw)) args).run _ =
    .ok (.returns v,last) by unfold Handler.returning; rw [StateT.run_map,body]; rfl] at run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj run)
  rw [empty,logged]
  exact closeBody _ body .nil

end ProvableZdr.Gate.Contracts.Reply
