import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Contracts.Sink.WaitHandler
import ProvableZdr.Gate.Contracts.Sink.ReplyOutcome
import ProvableZdr.Gate.Contracts.Sink.Growth
import ProvableZdr.Gate.Contracts.Sink.Sleep
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude LinuxUser.Syscalls HandlerEvents

private theorem keepUsage : KeepsEvents (LinuxUser.Syscalls.Wait4.UsageChoice.read) := by
  rw [Attempt.readUsage_def]
  let counter : SysM (BitVec 64) := do
    let .value n ← readAnswer | throw (.input .invalid)
    if n ≥ 2^64 then throw (.input .invalid)
    return BitVec.ofNat 64 n
  have quiet : KeepsEvents counter := by unfold counter; repeat' handler_event_step
  iterate 9 (apply keepBind (x := counter) quiet; intro)
  apply keepPure

private theorem keepWaitBody (target : WaitTarget) (addr usage : BitVec 64) (nohang : Bool) :
    KeepsEvents ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
  have dump : KeepsEvents LinuxUser.Syscalls.Wait4.DumpChoice.read := by
    unfold LinuxUser.Syscalls.Wait4.DumpChoice.read
    repeat' handler_event_step
  have status (core st) : KeepsEvents
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) core st) := by
    rw [Attempt.statusWord_def]
    repeat' first | exact dump | handler_event_step
  have select {α : Type} (pid : α → ProcessId) (a : α) (rest) : KeepsEvents (selectChild pid a rest) := by
    unfold selectChild
    repeat' handler_event_step
  have word (a v) : KeepsEvents (writeUser32 a v) := by
    unfold writeUser32
    rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def]
    unfold readSucceedsOr failStore modifyKernel
    repeat' first | apply keepAccess | handler_event_step
  have blocking (w) : KeepsEvents (block w) := by
    unfold block getSyscallEntry modifyCurrentTask modifyKernel getCurrentTask getCurrent
    repeat' handler_event_step
  rw [Attempt.doWait_def]
  unfold getCurrentTask
  repeat' first
    | apply blocking
    | apply select
    | exact keepUsage
    | apply status
    | apply word
    | apply keepWrite
    | handler_event_step

theorem wait_resume_events (target : WaitTarget) (addr usage : BitVec 64) :
    KeepsEvents (Wait4.resume target addr usage) := by
  unfold Wait4.resume
  apply keepWaitBody

private theorem keepWait (raw : RawArguments) : KeepsEvents (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first | apply keepWaitBody | handler_event_step

/-- A PID-1 wait4 reply only blocks or returns, including reaping and copying out resource usage. -/
theorem wait_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w)
    (ran : Syscalls.execute s.external 61 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have route : catalog.lookup 61 = some (fun raw => growingStacks (Wait4.execute raw)) := rfl
  obtain ⟨last,body,events,tasks⟩ := Cleanup.OpenEvents.dispatch_outcome_frame route ran
  have raw : r.events = [] := events.trans (keepGrowing (op := Wait4.execute args) (by apply keepWait) body)
  let observed := Sink.WaitView.handler.observe
  have facts : observed last.kernel = observed s.external ∧ Sink.ReturnedOrBlocked r.outcome := by
    apply Sink.growing_stacks_post (Wait4.execute args) (fun k => observed k = observed s.external)
      (fun o k => observed k = observed s.external ∧ Sink.ReturnedOrBlocked o) _ _ rfl body
    · intro ctx out last old took
      exact ⟨Sink.wait_entry_view .handler _ args _ _ _ old took, Sink.wait_entry_outcome args took⟩
    · intro current id start count permissions kind old
      unfold StackGrowth.grow
      split <;> exact old
  rcases facts.2 with ⟨n,returned⟩ | blocked
  · apply Eq.trans (Cleanup.completed_reply_value returned _ done_).2.2.1 raw
    intro t found
    have pending := congrArg (fun x => x.2.2) facts.1
    change (last.kernel.task? pid1).map Task.signalPending = (s.external.task? pid1).map Task.signalPending at pending
    have after : last.kernel.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using found
    obtain ⟨old,lookup,_⟩ := inv.endpoint.pid1Process.task
    simpa [after,lookup,inv.endpoint.pid1Quiet.not_pending lookup] using pending
  · exact (completeSyscall_blocked blocked done_).2.1.trans raw

end ProvableZdr.Gate.Contracts.Reply
