import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Time HandlerEvents

private theorem keepTimer (id : Int) (abs : Bool) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Time.Nanosleep LinuxUser.Syscalls.Time.Nanosleep.timerClock) id abs) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
  repeat' handler_event_step

private theorem keepSleep (args) : KeepsEvents (Nanosleep.execute args) := by
  have read (addr) : KeepsEvents (readUserTimeSpec addr) := by
    unfold readUserTimeSpec readUserBytes readSucceedsOr
    repeat' first | apply keepAccess | apply keepSpace | handler_event_step
  have deadline (clock n) : KeepsEvents (deadlineIn clock n) := by
    unfold deadlineIn readTime setTime modifyKernel
    repeat' handler_event_step
  have blocking (w) : KeepsEvents (block w) := by
    unfold block getSyscallEntry modifyCurrentTask modifyKernel getCurrentTask getCurrent
    repeat' handler_event_step
  unfold Nanosleep.execute
  repeat' first
    | apply keepTimer
    | apply read
    | apply deadline
    | apply blocking
    | unfold modifyCurrentTask
    | unfold modifyKernel
    | unfold getCurrentTask
    | unfold getCurrent
    | handler_event_step

/-- Starting a PID-1 clock sleep can return an argument error or park the task. Both leave the event list empty. -/
theorem sleep_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w)
    (ran : Syscalls.execute s.external 230 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have route : catalog.lookup 230 = some (fun raw => growingStacks (Nanosleep.execute
      (Nanosleep.Arguments.decode raw))) := rfl
  obtain ⟨last,body,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events route ran
  have raw : r.events = [] := events.trans (keepGrowing (op := Nanosleep.execute _)
    (by apply keepSleep) body)
  obtain ⟨_,returned⟩ | blocked :=
    (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.outcome_catalog) route
      ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.outcomes_growing)
       ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.sleep_outcomes) _)) ran
  · obtain ⟨_,found,_⟩ := inv.endpoint.pid1Process.task
    have off := (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.off_of_signal_view) found
      (inv.endpoint.pid1Quiet.not_pending found) ((SetterFrame.SleepCall.dispatch ran).tasks pid1)
    exact (quiet_return_events returned off done_).trans raw
  · exact (completeSyscall_blocked blocked done_).2.1.trans raw

end ProvableZdr.Gate.Contracts.Reply
