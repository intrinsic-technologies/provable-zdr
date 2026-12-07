import ProvableZdr.Gate.Contracts.Reply.TransferEvents

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls HandlerEvents
namespace PipeSignalEvents

private def PreservesState {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, op.run ctx = .ok (v,last) → last.kernel = ctx.kernel ∧ last.events = ctx.events

private theorem seq {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : PreservesState a) (rest : ∀ x, PreservesState (f x)) : PreservesState (a >>= f) := by
  intro ctx v last ran
  obtain ⟨x,mid,left,right⟩ := Attempt.run_bind_ok ran
  have a := first left
  have b := rest x right
  exact ⟨b.1.trans a.1,b.2.trans a.2⟩

private theorem get_ : PreservesState (get : SysM Context) := by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩
private theorem ret {α : Type} (v : α) : PreservesState (pure v) := by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩
private theorem stop {α : Type} (s : Stop) : PreservesState (throw s : SysM α) := by rintro _ _ _ ⟨⟩
private theorem answer : PreservesState readAnswer := by
  rintro ⟨k,ans,es,g,cpu⟩ _ _ h
  cases ans <;> cases h; exact ⟨rfl,rfl⟩

local macro "signal_step" : tactic => `(tactic| first
  | apply ret | apply get_ | apply stop | exact answer
  | (apply seq <;> try intro)
  | dsimp only
  | split)

private theorem prepare (tid t) : PreservesState (SendSignal.prepare tid t Signal.SIGPIPE Signal.SI_USER) := by
  have dropped (p) : SendSignal.discardInitStop p Signal.SIGPIPE = pure false := by rfl
  have ignore (k pid blocked act) : PreservesState (SendSignal.ignored k pid blocked act Signal.SIGPIPE) := by
    unfold SendSignal.ignored
    simp only [show (Signal.SIGPIPE == Signal.SIGKILL) = false by decide,Bool.and_false,Bool.false_eq_true,ite_false]
    repeat' signal_step
  have info (sender id proc user) : PreservesState (SendSignal.queueEntry sender id proc user Signal.SIGPIPE Signal.SI_USER) := by
    -- lean-x86: the queue allocation answer is `SendSignal.QueueAllocation.read`.
    unfold SendSignal.queueEntry SendSignal.QueueAllocation.read readSucceedsOr
    repeat' signal_step
  unfold SendSignal.prepare
  simp only [dropped]
  have task : PreservesState getCurrentTask := by unfold getCurrentTask; repeat' signal_step
  have proc : PreservesState getProcess := by unfold getProcess; repeat' signal_step
  have action (p) : PreservesState (SendSignal.action p Signal.SIGPIPE) := by
    unfold SendSignal.action
    repeat' signal_step
  repeat' first | exact task | exact proc | apply ignore | apply info | apply action | signal_step

/-- SIGPIPE may queue a signal, but an accepted send in global init cannot enter fatal group cleanup. -/
theorem send {ctx last : Context} {v} (target receiver)
    (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (caller : ctx.kernel.currentTask?.map Task.process = some .namespaceInit)
    (ran : (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER).run ctx = .ok (v,last)) :
    last.events = ctx.events := by
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := Attempt.run_bind_ok ran
  obtain ⟨kernel,events⟩ := prepare _ _ prep
  cases delivery with
  | dropped value => cases tail; exact events
  | queued info =>
    obtain ⟨⟨⟩,next,queue,done_⟩ := Attempt.run_bind_ok tail
    cases done_; cases queue; exact events
  | fatal =>
    obtain ⟨task,c,took,fatal⟩ := Attempt.run_bind_ok tail
    obtain ⟨same,found⟩ := Attempt.getCurrentTask_run took
    subst c
    have proc : task.process = .namespaceInit := by
      rw [kernel] at found
      simpa only [found,Option.map_some,Option.some.injEq] using caller
    rw [proc] at fatal
    have refused : (SendSignal.killCaller .namespaceInit Signal.SIGPIPE).run mid =
        .error (.gap "exiting PID 1 without a known nested PID namespace") := by
      have global : ProcessId.namespaceInit.requireNotGlobalInit mid.kernel.hostFacts.nestedPidNamespace =
          .error .exitInitNamespace := by rw [kernel,root]; rfl
      unfold SendSignal.killCaller Exit.fatal
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))))
      simp [global,liftRequire,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
        pure,Except.pure,Except.bind] <;> rfl
    rw [refused] at fatal
    contradiction

end PipeSignalEvents
end ProvableZdr.Gate.Contracts.Reply
