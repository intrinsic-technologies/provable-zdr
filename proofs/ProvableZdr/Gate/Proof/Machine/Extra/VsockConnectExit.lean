import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectHolder
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.ProcessExitCleanup

namespace ProvableZdr.Gate.Proof.VsockConnect
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Procs

/-- An admitted default-fatal exit starts exit work on each member from its
own task snapshot. Init's presence excludes the synchronous whole-machine path. -/
theorem Kept.fatal_handler {c l : Context} {pid status out} (ready : Files.DeliveryReady c.kernel)
    (ran : (Exit.fatal pid status).run c = .ok (out,l)) : Kept c.kernel l.kernel := by
  obtain ⟨init,hit,owner⟩ := Option.map_eq_some_iff.mp ready.init
  by_cases same : pid = .namespaceInit
  · rw [same] at ran
    unfold Exit.fatal at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,ready.root] at ran
    contradiction
  have allowed : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,same]
  cases proc : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,allowed,liftRequire,
      StateT.run_pure,Files.commit_group_eq,proc] at ran
    contradiction
  | some p =>
    have peer := ChildKept.fewer_threads hit (fun eq => same (eq.symm.trans owner))
    rw [fatal_run_with_peer _ proc (Nat.ne_of_lt peer) allowed] at ran
    cases ran
    exact Kept.groupExit c.kernel pid p status

theorem Kept.retired {k u tid} (rows : Retirement k u tid) : Kept k u := by
  rintro id file ⟨t,hit,held⟩
  rw [rows.task] at hit
  split at hit <;> first | contradiction | exact ⟨t,hit,held⟩

theorem Kept.notify {k u tid task} (result : KernelFrame.ExitNotify k u tid task) : Kept k u := by
  obtain ⟨v,status,reported,growth,retired,finish⟩ := result
  have prev := (Kept.tables growth.quiet.tasks).trans (Kept.retired retired)
  let marked := (VM.retireExitTask v tid task.process).modifyProcess tid.toProcessId fun p =>
    {p with groupExit := some status,leaderExitStatus := some reported}
  have markedRows : Kept k marked := prev.trans (Kept.tables rfl)
  rcases finish with rfl | rfl
  · exact markedRows
  · exact markedRows.trans (Kept.reap _ _)

theorem Kept.release {k u tid task work} (result : KernelFrame.ExitRelease k u tid task work) : Kept k u := by
  obtain ⟨v,_,_,growth,rfl,_,rows,_⟩ := result
  let change := fun t : Task => {t with phase := Task.Phase.exiting {work with stage := .notify}}
  have frame : Kept k (v.modifyTask tid change) :=
    (Kept.tables growth.quiet.tasks).modify tid change (fun _ _ _ held => by cases held)
  exact frame.trans (Kept.tables rows.tasks)

private theorem memory {k u : KernelData} (frame : MemoryFrame k u) : Kept k u := by
  cases frame; exact Kept.tables rfl

private theorem mark {base k : KernelData} {tid} {task : Task} {work : Task.ExitWork}
    (before : Kept base k) (row : base.task? tid = some task) (ph : task.phase = .exiting work)
    (active : work.stage = .cleanup) (next : Task.ExitWork) (wait : next.wait = work.wait) :
    Kept base {k.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} := by
  apply Kept.trans (m := k.modifyTask tid (fun t => {t with phase := .exiting next})) _ (Kept.tables rfl)
  apply before.modify
  intro t file hit held
  refine ⟨task,row,?_⟩
  cases sn : next.stage <;> simp_all [Task.heldWait,Task.holdsResources,Task.exitWork]

theorem Kept.cleanup_body {ctx last : Context} {out tid task work clear}
    (gates : GateWaits ctx.kernel) (selected : ctx.kernel.current = some tid)
    (owner : ctx.kernel.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (out,last)) :
    out = .exits ∧ Kept ctx.kernel last.kernel := by
  unfold Exit.advance at raw
  obtain ⟨caller, _, getId, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, idEq⟩ := run_getCurrent getId
  obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
  obtain ⟨t, _, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, row⟩ := run_getCurrentTask getTask
  obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some, owner,
    Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  cases store : work.childTidStore with
  | some address =>
    rw [store] at raw
    obtain ⟨_, mid, copied, raw⟩ := run_bind_ok raw
    have frame := MemoryFrame.scalar (n := 4) copied
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    exact ⟨rfl,mark (memory frame) owner phase stage _ rfl⟩
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact ⟨rfl,mark (Kept.refl _) owner phase stage _ rfl⟩
    · obtain ⟨_, mid, cleanup, raw⟩ := run_bind_ok raw
      have frame := MemoryFrame.exitCleanup gates cleanup
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact ⟨rfl,mark (memory frame) owner phase stage _ rfl⟩

/-- A cleanup can alter memory and advance the exiting task's stage.
Release ends its hold, and publication can remove the task or reap its group. -/
theorem Kept.exitReply {s u : KernelState} {tid task work answers r es} (mi : MachineInv s)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Kept s.external u.external := by
  suffices result : r.outcome = .exits ∧ Kept s.external r.kernel by
    rw [(completeSyscall_exits result.1 done_).1]
    exact result.2
  cases st : work.stage with
  | notify =>
    obtain ⟨out,body⟩ := KernelFrame.exit_notify_result mi selected found phase st ran
    exact ⟨out,Kept.notify body⟩
  | release =>
    obtain ⟨out,body⟩ := KernelFrame.exit_release_result mi.pid1.noKvm mi.sockets selected found st ran
    exact ⟨out,Kept.release body⟩
  | cleanup =>
    obtain ⟨_,facts⟩ := mi.procs
    obtain ⟨last,body,kernel⟩ := Walk.runOutcome_ok ran
    rw [kernel]
    unfold advanceExit at body
    apply KernelFrame.stack_retries (Q := fun out u => out = .exits ∧ Kept s.external u) _ body
    intro c last out growth raw
    have got : c.kernel.task? tid = some task := by simpa only [KernelData.task?,growth.quiet.tasks] using found
    obtain ⟨exits,rows⟩ := Kept.cleanup_body (facts.waits.of_tasks growth.quiet.tasks) (growth.quiet.current.trans selected)
      got phase st raw
    exact ⟨exits,(Kept.tables growth.quiet.tasks).trans rows⟩

end ProvableZdr.Gate.Proof.VsockConnect
