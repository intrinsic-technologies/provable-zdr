import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Contracts.Launch.ForkParentFrame

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls HandlerEvents

private theorem keepIf {α : Type} {cond : Prop} [Decidable cond] {a b : SysM α}
    (left : KeepsEvents a) (right : KeepsEvents b) : KeepsEvents (if cond then a else b) := by
  split <;> assumption

private theorem keepCurrent : KeepsEvents getCurrent := by unfold getCurrent; repeat' handler_event_step
private theorem keepTask : KeepsEvents getCurrentTask := by unfold getCurrentTask; repeat' handler_event_step
private theorem keepProcess : KeepsEvents getProcess := by unfold getProcess; repeat' handler_event_step
private theorem keepFs : KeepsEvents getFsContext := by unfold getFsContext; repeat' handler_event_step
private theorem keepTable : KeepsEvents getFileTable := by unfold getFileTable; repeat' handler_event_step
private theorem keepEntry : KeepsEvents getSyscallEntry := by
  unfold getSyscallEntry
  repeat' first | apply keepTask | handler_event_step

set_option maxHeartbeats 1000000 in
private theorem keepFork : KeepsEvents Fork.execute := by
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change KeepsEvents (Clone.execute args)
  have fork : args.isFork = true := by decide
  have flag (f : BitVec 32) (mem : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide
  have stack : (args.stack != 0) = false := by decide
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute,fork,flag,flags,stack,
    Bool.false_and,Bool.true_and,Bool.or_false,Bool.false_or,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  repeat' first
    | apply keepIf
    | apply keepSpace
    | apply keepTask
    | apply keepCurrent
    | apply keepProcess
    | apply keepFs
    | apply keepEntry
    | apply keepTable
    | handler_event_step

/-- A fork preserves the caller's task and emits no packet, whether allocation succeeds or fails. -/
theorem fork_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w) (current : s.external.current = some pid1)
    (ran : Syscalls.execute s.external 57 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have route : catalog.lookup 57 = some (Handler.returning fun _ => Fork.execute) := rfl
  obtain ⟨_,last,_,post,body,_,sweep,final⟩ := Proof.Files.dispatch_return route ran
  have same : (r.kernel.task? pid1).map Proof.forkSettled = (s.external.task? pid1).map Proof.forkSettled := by
    rw [final]
    exact (congrArg (fun tasks => (tasks.get? pid1).map Proof.forkSettled) (Proof.Files.driver_tasks sweep)).trans
      (fork_parent_task current body)
  apply returning_reply_events (fun t found => by
      obtain ⟨t0, found0, eq0⟩ := Proof.forkSettled_found same found
      have quiet0 := inv.endpoint.pid1Quiet.not_pending found0
      rw [eq0]
      exact quiet0) route _ ran done_
  apply keepFork

end ProvableZdr.Gate.Contracts.Reply
