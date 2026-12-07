import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvWalk
import ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents
import ProvableZdr.Gate.Proof.Faithful.PublicationRows

/-! # A fatal signal from a handler emits nothing

`Exit.fatal pid` from a kernel with `Files.DeliveryReady`: PID 1's group refuses (`checkInitExit`
under a known non-nested namespace), any other group has PID 1 as a peer, so the fast path that
runs the exit stages (and the notify stage's `Event.exit`) is not taken
(`fatal_run_with_peer`, as in `Frame.Publication.Rows.fatal`). Hence a SIGPIPE send keeps the
events, and so does a pipe write pass (a copy of the main proof's `PipeWriteEvents.pass` with
`DeliveryReady` in place of PID 1's caller facts). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Contracts.Reply.HandlerEvents

theorem fatal_events {ctx last : Context} {pid : ProcessId} {status value}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Exit.fatal pid status).run ctx = .ok (value,last)) : last.events = ctx.events := by
  by_cases init : pid = .namespaceInit
  · unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, init, ready.root] at ran
    contradiction
  have ok : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  cases grp : ctx.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, ok, liftRequire,
      StateT.run_pure, Files.commit_group_eq, grp] at ran
    contradiction
  | some p =>
    obtain ⟨t,present,identity⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads present (fun eq => init (eq.symm.trans identity))
    rw [fatal_run_with_peer status grp (Nat.ne_of_lt peer) ok] at ran
    cases ran
    rfl

/-- A SIGPIPE send from a kernel with `DeliveryReady` keeps the events. -/
theorem signal_ev {ctx last : Context} {v} (target receiver) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER).run ctx = .ok (v,last)) :
    last.events = ctx.events := by
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := run_bind_ok ran
  obtain ⟨kernel,events⟩ := (privconst% ProvableZdr.Gate.Contracts.Reply.PipeSignalEvents
    ProvableZdr.Gate.Contracts.Reply.PipeSignalEvents.prepare) target receiver prep
  cases delivery with
  | dropped value => cases tail; exact events
  | queued info =>
    obtain ⟨⟨⟩,next,queue,done_⟩ := run_bind_ok tail
    cases done_; cases queue; exact events
  | fatal =>
    obtain ⟨task,c,took,fatal⟩ := run_bind_ok tail
    obtain ⟨same,found⟩ := Contracts.Attempt.getCurrentTask_run took
    subst c
    unfold SendSignal.killCaller at fatal
    exact (fatal_events (kernel ▸ ready) fatal).trans events

namespace EvPipe

private theorem afterGet {α : Type} {f : Context → SysM α} {ctx last : Context} {v}
    (ran : ((get : SysM Context) >>= f).run ctx = .ok (v,last)) : (f ctx).run ctx = .ok (v,last) := ran

local macro "pipe_unfold " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe name.getId.eraseMacroScopes)))

local macro "pipe_unfold_at " name:ident h:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe name.getId.eraseMacroScopes)) at $h:ident)

theorem notify (id first) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) :=
  (privconst% ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents.notify) id first

theorem read (bufs n fault) : KeepsEvents (LinuxUser.Syscalls.Files.readBuffers bufs n fault) :=
  (privconst% ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents ProvableZdr.Gate.Contracts.Reply.PipeWriteEvents.read) bufs n fault

theorem discardAnswer : KeepsEvents (discard readAnswer) := by
  rintro ⟨k,answers,log,g,cpu⟩ _ _ ran
  cases answers <;> cases ran; rfl

/-- lean-x86: a pipe write reads its failure answers with `Pipe.WriteChoice.read`. -/
private theorem writeChoice (chunks : Nat) : KeepsEvents (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read peekAnswers
  repeat' first | exact discardAnswer | keep_walk

set_option maxHeartbeats 3000000 in
/-- Copy of the main proof's `PipeWriteEvents.pass`, from a kernel with `DeliveryReady`. -/
theorem pass {ctx last : Context} {v} (file opened id buffers count written first)
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first).run ctx = .ok (v,last)) : last.events = ctx.events := by
  pipe_unfold_at LinuxUser.Syscalls.Pipe.writePass ran
  obtain ⟨pipe,mid,lookup,rest⟩ := run_bind_ok ran
  have same : mid = ctx := by
    pipe_unfold_at LinuxUser.Syscalls.Pipe.pipeOf lookup
    have actual := afterGet lookup
    split at actual <;> cases actual; rfl
  subst mid
  have tail := afterGet rest
  dsimp only at tail
  by_cases noReader : (!ctx.kernel.pipeHasReader id) = true
  · rw [ite_eq_left noReader] at tail
    obtain ⟨tid,c,current,afterCurrent⟩ := run_bind_ok tail
    have same : c = ctx := by
      unfold getCurrent at current
      have actual := afterGet current
      split at actual <;> cases actual; rfl
    subst c
    obtain ⟨receiver,look,task,afterTask⟩ := run_bind_ok afterCurrent
    obtain ⟨same,_⟩ := Contracts.Attempt.getCurrentTask_run task
    subst look
    obtain ⟨out,mid,sent,afterSend⟩ := run_bind_ok afterTask
    have events := signal_ev _ _ ready sent
    obtain ⟨⟨⟩,next,wake,done_⟩ := run_bind_ok afterSend
    have quiet := (notify _ _ wake).trans events
    split at done_ <;> cases done_ <;> exact quiet
  · rw [ite_eq_right noReader] at tail
    suffices keep : KeepsEvents _ from keep tail
    repeat' first
      | (with_reducible apply keepBranch)
      | apply read
      | apply notify
      | apply writeChoice
      | exact discardAnswer
      | (pipe_unfold LinuxUser.Syscalls.Pipe.notifyReaders)
      | (pipe_unfold LinuxUser.Syscalls.Pipe.setPipe)
      | refine Contracts.Reply.TransferEvents.keepForIn _ _ _ (fun _ _ => ?_)
      | keep_walk

end EvPipe

end ProvableZdr.Gate.Proof.KfSigkill
