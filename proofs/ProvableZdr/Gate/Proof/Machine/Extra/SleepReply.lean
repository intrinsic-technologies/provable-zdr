import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import ProvableZdr.Gate.Proof.Machine.Extra.WaitInstall
import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Contracts.Sink.Sleep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt

def sleepMemory (k : KernelData) : KernelData := {k with tasks := {},time := {}}

/-- A handler whose only changes are task rows and time leaves the parent's memory intact. -/
theorem sleep_body_memory {c last : Context} {out} (args : Time.Nanosleep.Arguments)
    (run : (Time.Nanosleep.execute args).run c = .ok (out,last)) :
    sleepMemory last.kernel = sleepMemory c.kernel := by
  let S := fun k : KernelData => sleepMemory k = sleepMemory c.kernel
  apply Procs.sleep_outcomes (S := S) (T := fun _ k => S k) args _ _ _ _ (show S c.kernel from rfl) run
  · intro _ _ same; exact same
  · intro ctx mid v (same : S ctx.kernel) ran
    obtain ⟨_,_,_,_,eq⟩ := Contracts.Attempt.modifyCurrentTask_run ran
    rw [eq]
    exact same
  · intro clock ctx mid v (same : S ctx.kernel) ran
    obtain ⟨tm,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]
    exact same
  · intro timer ctx mid v (same : S ctx.kernel) ran
    obtain ⟨_,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
    rw [eq]
    exact same

/-- A clock sample can advance time. The only task edit before blocking clears
the caller's restart block, and the block itself installs the saved deadline. -/
private structure SleepRows (base k : KernelData) (t : Task) (phase : Task.Phase) : Prop where
  fields : k = {base with tasks := k.tasks,time := k.time}
  actor : ∃ restart, k.task? pid1 = some {t with phase,restartBlock := restart}
  peers : ∀ id, id ≠ pid1 → k.task? id = base.task? id

private theorem SleepRows.set {b k t phase restart} (rows : SleepRows b k t phase) (next : Task.Phase) :
    SleepRows b (k.setTask pid1 {t with phase := next,restartBlock := restart}) t next := by
  refine ⟨?_,⟨restart,by simp [task?_setTask]⟩,?_⟩
  · rw [rows.fields]; rfl
  · intro id ne; rw [task?_setTask,ite_eq_right ne.symm]; exact rows.peers _ ne

private theorem sleep_body_rows {base : KernelData} {t : Task} {entry : SyscallEntry}
    (current : base.current = some pid1) (found : base.task? pid1 = some t)
    (phase : t.phase = .syscall entry) (args : Time.Nanosleep.Arguments)
    {c last : Context} (atBase : c.kernel = base) (ran : (Time.Nanosleep.execute args).run c = .ok (.blocked,last)) :
    ∃ timer, SleepRows base last.kernel t (.blocked entry (.sleep timer)) := by
  let S := fun k => SleepRows base k t (.syscall entry)
  let T := fun (out : Outcome) k => out = .blocked → ∃ timer, SleepRows base k t (.blocked entry (.sleep timer))
  have init : S c.kernel := by
    rw [atBase]
    exact ⟨rfl,⟨t.restartBlock,by simpa only [←phase] using found⟩,fun _ _ => rfl⟩
  apply Procs.sleep_outcomes (S := S) (T := T) args _ _ _ _ init ran rfl
  · intro _ _ _ impossible; cases impossible
  · intro ctx last val (rows : S ctx.kernel) clear
    obtain ⟨tid,old,selected,oldAt,edit⟩ := modifyCurrentTask_run clear
    have cur : ctx.kernel.current = some pid1 := (congrArg KernelData.current rows.fields).trans current
    cases Option.some.inj (cur.symm.trans selected)
    obtain ⟨restart,row⟩ := rows.actor
    cases Option.some.inj (row.symm.trans oldAt)
    rw [edit]
    exact rows.set _
  · intro clock ctx last value (rows : S ctx.kernel) tick
    obtain ⟨now,eq⟩ := Contracts.Sink.read_time_kernel tick
    rw [eq]
    exact ⟨by rw [rows.fields], rows.actor,rows.peers⟩
  · intro timer ctx last value (rows : S ctx.kernel) parked _
    obtain ⟨_,tid,old,saved,selected,oldAt,was,edit⟩ := block_run_frame parked
    have cur : ctx.kernel.current = some pid1 := (congrArg KernelData.current rows.fields).trans current
    cases Option.some.inj (cur.symm.trans selected)
    obtain ⟨restart,row⟩ := rows.actor
    cases Option.some.inj (row.symm.trans oldAt)
    cases Task.Phase.syscall.inj was
    exact ⟨timer,edit ▸ rows.set _⟩

private theorem sleep_handler_rows {k : KernelData} {answers cpu result}
    (call : KernelData.PendingSyscall k pid1)
    (ran : Syscalls.execute k 230 (Engine.syscallArguments call.entry.context) answers cpu = .ok result)
    (blocked : result.outcome = .blocked) :
    ∃ grown timer, KernelFrame.Grows k grown ∧ SleepRows grown result.kernel call.task (.blocked call.entry (.sleep timer)) := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨last,run,eq⟩ := blocked_catalog_handler
    (op := fun raw => growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw))) rfl ran blocked
  rw [eq]
  apply KernelFrame.stack_retries (Q := fun out m => out = .blocked → ∃ grown timer, KernelFrame.Grows k grown ∧
    SleepRows grown m call.task (.blocked call.entry (.sleep timer))) _ run rfl
  intro c last out growth body same
  subst out
  have selected := growth.quiet.current.trans cur
  have hit : c.kernel.task? pid1 = some call.task := by simpa only [KernelData.task?,growth.quiet.tasks] using found
  obtain ⟨timer,rows⟩ := sleep_body_rows selected hit phase _ rfl body
  exact ⟨_,timer,growth,rows⟩

/-- A blocking PID-1 clock_nanosleep reply preserves the other tasks' saved
ranges through stack growth and records the issuing entry and remainder. -/
theorem blocked_sleep_reply_step {h s u answers es r}
    (stop : KernelStop h s) (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 230)
    (ran : Syscalls.execute s.external 230 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) (finish : Engine.completeSyscall P s pid1 r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨grown,timer,growth,rows⟩ := sleep_handler_rows call ran blocked
  let phase := Task.Phase.blocked call.entry (.sleep timer)
  obtain ⟨restart,row⟩ := rows.actor
  let task := {call.task with phase,restartBlock := restart}
  have hit : r.kernel.task? pid1 = some task := row
  have cur : r.kernel.current = some pid1 :=
    (congrArg KernelData.current rows.fields).trans (growth.quiet.current.trans call.selected)
  have other (id) (ne : id ≠ pid1) : r.kernel.task? id = s.external.task? id := by
    rw [rows.peers id ne]; simp only [KernelData.task?,growth.quiet.tasks]
  have parent : ParentWaitArgs call.entry (.sleep timer) := by
    obtain ⟨tid,t,e,w,selected,seen,was,args⟩ := sleep_reply_operands call number ran blocked
    cases Option.some.inj (cur.symm.trans selected)
    cases Option.some.inj (hit.symm.trans seen)
    exact (Task.Phase.blocked.inj was).2.symm ▸ args
  have storage := rows.fields
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true,
    blocked,cur,beq_self_eq_true,Bool.and_true] at finish
  split at finish
  · cases finish
    apply formed_after_growth stop call task rfl (.inr (.inr ⟨_,rfl⟩)) True.intro
      (fun ne => (ne rfl).elim) (fun _ => parent) rfl rfl rfl growth _ hit other
    change {r.kernel with current := none} = _
    rw [storage]
  · simp only [hit] at finish
    dsimp only [task,phase] at finish
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at finish
    cases finish
    apply formed_after_growth stop call (Rseq.scheduleRefresh task) rfl (.inr (.inr ⟨_,rfl⟩)) True.intro
      (fun ne => (ne rfl).elim) (fun _ => parent) rfl rfl rfl growth
    · change {r.kernel.modifyTask pid1 Rseq.scheduleRefresh with current := none} = _
      rw [storage]; rfl
    · change (r.kernel.modifyTask pid1 _).task? pid1 = _
      simp [task?_modifyTask,hit]
    · intro id ne; change (r.kernel.modifyTask pid1 _).task? id = _
      simp [task?_modifyTask,ne.symm,other id ne]

end ProvableZdr.Gate.Proof.Extra.KernelStop
