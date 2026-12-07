import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs
open ExecIsolation ExecIsolation.CompleteNoGrowthProof

/-- The executable a pending exec pins (`PendingExec.files` also names an opened interpreter). -/
def execFile : PendingExec → FileId
  | .install file .. => file
  | .killed file _ => file

/-- With the parent still in another thread group, the fatal loader branch
appends its event and stages SIGSEGV. The exit cannot drain the whole machine. -/
private theorem fatal {ctx last : Context} {tid : Tid} {t init : Task} {file}
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some t)
    (parent : ctx.kernel.task? pid1 = some init) (other : tid ≠ pid1)
    (leader : t.process = tid.toProcessId) (apart : init.process ≠ t.process)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx = .ok (.exits,last)) :
    Event.execLoaderDeath tid.toProcessId file ∈ last.events := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨caller,c1,got,ran⟩ := run_bind_ok ran
  obtain ⟨eq,hit⟩ := run_getCurrentTask got
  rw [eq] at ran
  obtain rfl : t = caller := by simpa [KernelData.currentTask?,current,found] using hit
  obtain ⟨_,c2,logged,ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_,c3,cleared,ran⟩ := run_bind_ok ran
  cases cleared
  have nonInit : t.process ≠ .namespaceInit := by
    rw [leader]
    intro eq
    apply other
    cases tid
    exact congrArg (fun p : ProcessId => Tid.mk p.val) eq
  have clear : ctx.kernel.clearUnkillable t.process = ctx.kernel := by simp [KernelData.clearUnkillable,nonInit]
  have permitted : t.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,nonInit]
  simp only [clear] at ran
  cases proc : ctx.kernel.process? t.process with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,permitted,liftRequire,
      StateT.run_pure,Files.commit_group_eq,proc] at ran
    contradiction
  | some p =>
    rw [fatal_run_with_peer (ctx := {ctx with events := ctx.events ++ [.execLoaderDeath t.process file]}) _ proc (Nat.ne_of_lt (ChildKept.fewer_threads parent apart)) permitted] at ran
    cases ran
    simp [leader]

set_option maxHeartbeats 1600000 in
/-- At completion, successful installation cannot exit. A killed image or a
failed post-commit allocation emits a loader death for the selected inode. -/
theorem complete {h s tid} {call : KernelData.PendingSyscall s.external tid} {work : PendingExec} {c last : Context}
    (src : SourceFacts h s) (other : tid ≠ pid1) (nr : Engine.syscallNumber call.entry.context = 59)
    (at0 : c.kernel = s.external.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)))
    (ran : (Execve.complete work).run c = .ok (.exits,last)) : Event.execLoaderDeath tid.toProcessId (execFile work) ∈ last.events := by
  have mi := src.machine
  have pk : PrefixData s.external := src.extra.prefixData mi
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨_, leader, only, init, initFound, _, _, apart⟩ := ExecReplyPathProof.child_start mi call nr
  have robust : call.task.robustHead = 0 := (src.extra.stop.exitWork _ _ found).1
  have childSpace : call.task.space ≠ ⟨0⟩ := pk.peer_space_ne_zero other found
  have initSpace : init.space = ⟨0⟩ := pk.bssValid.pid1Space init initFound
  have hcur : c.kernel.current = some tid := by rw [at0]; exact current
  have hlook : ∀ x, c.kernel.task? x = if tid = x then some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task))
      else s.external.task? x := by
    intro x
    rw [at0]
    by_cases same : tid = x
    · subst same; simp [task?_setTask]
    · simp only [same, ↓reduceIte, KernelData.task?, KernelData.setTask, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert, LinuxUserProofs.tid_compare_eq]
  have hfound : c.kernel.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)) := by
    rw [hlook]; simp
  have hleader : (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)).process.leaderTid = tid := leader
  unfold Execve.complete at ran
  obtain ⟨caller,c1,r1,ran⟩ := run_bind_ok ran
  obtain ⟨eq1,sel1⟩ := run_getCurrent r1
  rw [eq1] at ran
  obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
  obtain ⟨running,c2,r2,ran⟩ := run_bind_ok ran
  obtain ⟨eq2,cur2⟩ := run_getCurrentTask r2
  rw [eq2] at ran
  obtain rfl : Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) = running := by
    simpa [KernelData.currentTask?,hcur,hfound] using cur2
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [hleader,beq_self_eq_true,ite_true] at ran
  obtain ⟨_,c3,set,ran⟩ := run_bind_ok ran
  cases set
  have replaced : ∀ (g : KernelData), g.tasks = ((c.kernel.modifyProcess call.task.process
      (fun p => { p with exitedLeader := none, signalTarget := none })).tasks.erase tid).insert tid
      { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0 } → ∀ x,
      g.task? x = if tid = x then some { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0 }
        else c.kernel.task? x :=
    fun g eq x => task_replaced eq x
  have alone : ∀ (g : KernelData), g.tasks = ((c.kernel.modifyProcess call.task.process
      (fun p => { p with exitedLeader := none, signalTarget := none })).tasks.erase tid).insert tid
      { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0 } →
      ∀ id t, g.task? id = some t → id ≠ tid → t.space ≠ (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)).space := by
    intro g eq id t got ne
    rw [replaced g eq id, if_neg (fun e => ne e.symm), hlook, if_neg (fun e => ne e.symm)] at got
    rcases only id t got with mine | isInit
    · exact (ne mine).elim
    · subst isInit
      obtain rfl : init = t := Option.some.inj (initFound.symm.trans got)
      rw [initSpace]
      exact fun e => childSpace e.symm
  have robust' : (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)).robustHead = 0 := robust
  obtain ⟨_,c4,rcl,ran⟩ := run_bind_ok ran
  rw [cleanup_noop _ robust' (alone _ ?_)] at rcl
  rotate_left
  · rfl
  cases rcl
  obtain ⟨_,c5,rmod,ran⟩ := run_bind_ok ran
  obtain ⟨tid5, t5, cur5, found5, k5⟩ := run_modifyCurrentTask rmod
  obtain rfl : tid = tid5 := Option.some.inj cur5
  rw [replaced _ ?_ tid, if_pos rfl] at found5
  rotate_left
  · rfl
  obtain rfl : { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0 } = t5 := Option.some.inj found5
  have cur6 : c5.kernel.current = some tid := by rw [k5]; rfl
  have found6 : c5.kernel.task? tid = some
      (Rseq.clear { Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0, robustHead := 0, clearChildTid := 0 }) := by
    rw [k5, task?_setTask]; simp
  have init6 : c5.kernel.task? pid1 = some init := by
    rw [k5, setTask_other other, replaced _ ?_ pid1, if_neg other, hlook, if_neg other]
    · exact initFound
    · rfl
  have own := mi.procs.choose_spec.leaders tid call.task found
  cases work with
  | killed file _ => exact fatal cur6 found6 init6 other own apart ran
  | install file exe input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have eq := Execs.reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      apply fatal (ctx := c6) (t := Rseq.clear {Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) with threadOrder := 0, robustHead := 0, clearChildTid := 0}) (init := init) (tid := tid) _ _ _ other own apart ran <;> rw [eq] <;> assumption
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      obtain ⟨_,_,_,ran⟩ := run_bind_ok ran
      cases ran

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeath
