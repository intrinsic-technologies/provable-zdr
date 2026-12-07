import ProvableZdr.Gate.Proof.Machine.Fields.MasksDeparted
import ProvableZdr.Gate.Proof.Machine.ProcessExitNotify

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk Procs

theorem stage_rows {s u : KernelState} {tid task work answers r es}
    {A : KernelData → Prop} (old : A s.external)
    (grow : ∀ k id start count permissions kind, A k → A (StackGrowth.grow k id start count permissions kind))
    (current : s.external.current = some tid)
    (found : s.external.task? tid = some task)
    (body : ∀ {ctx last : Context} {v}, A ctx.kernel → ctx.kernel.current = some tid →
      ctx.kernel.task? tid = some task → (Exit.advance work).run ctx = .ok (v, last) →
      v = .exits ∧ Rows last.kernel)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Rows u.external := by
  obtain ⟨last, accepted, eq⟩ := runOutcome_ok ran
  have kept : r.outcome = .exits ∧ Rows last.kernel := by
    refine retry_exit (P := fun k => A k ∧ k.current = some tid ∧ k.task? tid = some task)
      (Q := fun v k => v = .exits ∧ Rows k) ?_ (fun h => body h.1 h.2.1 h.2.2)
      ⟨old, current, found⟩ accepted
    intro k id start count perm kind h
    refine ⟨grow _ _ _ _ _ _ h.1, ?_⟩
    unfold StackGrowth.grow
    split <;> exact h.2
  rw [(completeSyscall_exits kept.1 done_).1, eq]
  exact kept.2

private theorem survivors {k u : KernelData} (h : Rows k)
    (tasks : ∀ id t, u.task? id = some t → ∃ b, k.task? id = some b ∧ taskSignalView b = taskSignalView t)
    (groups : ∀ id t p, u.task? id = some t → u.process? id.toProcessId = some p → k.process? id.toProcessId = some p) :
    Rows u := by
  constructor
  · intro id t row
    obtain ⟨b, found, eq⟩ := tasks id t row
    have mask := congrArg (fun x => x.2.2.2.2) eq
    rw [← show b.blockedSignals = t.blockedSignals from mask]
    exact h.mask id b found
  · intro id t p row group active live i mem number
    obtain ⟨b, found, eq⟩ := tasks id t row
    have work : b.exitWork = t.exitWork := congrArg (fun x => x.2.1) eq
    have queue : b.pendingSignals = t.pendingSignals := congrArg (fun x => x.2.2.1) eq
    exact h.queue id b p found (groups id t p row group) (work.trans active) live i
      (mem.imp (fun x => queue.symm ▸ x) (fun x => x)) number

theorem Rows.reap {k : KernelData} (h : Rows k) (pid : ProcessId) : Rows (k.reapProcess pid) := by
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
  apply survivors h
  · intro id t found
    have eq := reap_task_signalView k pid id
    rw [found] at eq
    exact Option.map_eq_some_iff.mp eq.symm
  · intro id t p row group
    simp only [KernelData.process?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at group
    split at group
    · contradiction
    · exact group

private theorem publish {k u : KernelData} {tid : Tid} (pub : Publication k u tid) (h : Rows k) : Rows u := by
  apply survivors h
  · intro id t found
    rw [pub.task] at found
    split at found
    · contradiction
    · exact ⟨t,found,rfl⟩
  · intro id t p row group
    have diff : tid ≠ id := by
      intro same; subst id; rw [pub.task, ite_eq_left rfl] at row; contradiction
    have other : tid.toProcessId ≠ id.toProcessId := fun eq => diff (congrArg ProcessId.leaderTid eq)
    exact (pub.other id.toProcessId other).symm.trans group

private theorem finish_rows {k retired : KernelData} {tid} (r : Retirement k retired tid) {child} (old : Facts k child) (masks : Rows k) (init : Pid1ProcessFacts k)
    (quiet : Cleanup.Pid1SignalsQuiet k) (actions : Files.defaultActions k) (off : tid ≠ pid1)
    {status reported final es}
    (ran : retired.finishProcess tid.toProcessId status reported = .ok (final, es)) : Rows final := by
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  have groupAt := r.other .namespaceInit other
  have initAt : retired.task? pid1 = k.task? pid1 := by rw [r.task, ite_eq_right off]
  have tables := r.rest
  simp only [restView, Prod.mk.injEq] at tables
  have init' : Pid1ProcessFacts retired := by
    refine ⟨r.root.trans init.rootNamespace, tables.2.2.2.2.2.2.1.trans init.reaper, ?_, ?_⟩
    · rw [initAt]; exact init.task
    · rw [groupAt]; exact init.group
  have quiet' : Cleanup.Pid1SignalsQuiet retired :=
    ⟨fun t hit => quiet.task t (initAt.symm.trans hit), fun p hit => quiet.group p (groupAt.symm.trans hit)⟩
  obtain ⟨before, after, was, now, _⟩ := r.group
  obtain ⟨next, finish, choice⟩ := finish_child_cases ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitNotify ProvableZdr.Gate.Proof.Procs.Retirement.parents) r old.parents) init' quiet'
    (fun p hit => actions .namespaceInit p (groupAt.symm.trans hit) _) other now status reported
  cases Prod.mk.inj (Except.ok.inj (ran.symm.trans finish)) |>.1
  let pub := r.publish status reported
  have kept := publish pub masks
  rcases choice with rfl | rfl
  · exact kept
  · exact kept.reap _
theorem notify_rows {s u : KernelState} {tid task work child answers r es}
    (mi : MachineInv s) (old : Facts s.external child) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .notify)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Rows u.external := by
  have notInit : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨t, init, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (init.symm.trans found)
    simp [Task.exitWork, phase] at alive
  let A (k : KernelData) := Rows k ∧ Facts k child ∧ Pid1ProcessFacts k ∧ Cleanup.Pid1SignalsQuiet k ∧
    Files.defaultActions k
  apply stage_rows (A := A)
    ⟨Rows.of_fields mi.masks, old, mi.pid1.pid1Process, mi.pid1.pid1Quiet, mi.defaultActions⟩
    _ current found _ ran done_
  · rintro k id start count perm kind ⟨masks, f, init, quiet, actions⟩
    refine ⟨masks.grow id start count perm kind, f.grow id start count perm kind, ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨⟨init.rootNamespace, init.reaper, init.task, init.group⟩,
      ⟨quiet.task, quiet.group⟩, actions⟩
  · rintro ctx last out ⟨masks, f, init, quiet, actions⟩ selected owner raw
    have leader := f.leaders tid task owner
    obtain ⟨g, group⟩ := row_process f.tasks owner
    have retired : Retirement ctx.kernel (VM.retireExitTask ctx.kernel tid task.process) tid := by
      rw [leader] at group ⊢
      exact Retirement.retire _ _ _ _ owner group
    have other : task.process ≠ .namespaceInit := fun eq => notInit (congrArg ProcessId.leaderTid (leader.symm.trans eq))
    unfold Exit.advance at raw
    obtain ⟨caller, c1, getId, raw⟩ := run_bind_ok raw
    obtain ⟨one, idEq⟩ := run_getCurrent getId
    rw [one] at raw
    obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
    obtain ⟨t, c2, getTask, raw⟩ := run_bind_ok raw
    obtain ⟨two, row⟩ := run_getCurrentTask getTask
    rw [two] at raw
    obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some,
      owner, Option.some.injEq] using row
    have raw := Transfers.run_get_bind raw
    rw [stage] at raw
    dsimp only at raw
    obtain ⟨adopted, c3, reparented, tail⟩ := run_bind_ok raw
    have plain := reparent_run (VM.retireExitTask ctx.kernel tid task.process) tid task ctx other
      (retired.noChildren f notInit)
    obtain ⟨same, stayed⟩ : adopted = VM.retireExitTask ctx.kernel tid task.process ∧ c3 = ctx :=
      Prod.mk.inj (Except.ok.inj (reparented.symm.trans plain))
    rw [same, stayed] at tail
    have noMembers := retired.noMembers f.leaders
    rw [← leader] at noMembers
    simp only [noMembers, Bool.false_eq_true, ite_false] at tail
    obtain ⟨_, c4, checked, more⟩ := run_bind_ok tail
    split at more
    · obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
      obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
      cases set
      cases tail
      obtain ⟨final, events⟩ := pair
      have result := run_liftM_gap finished
      exact ⟨rfl, finish_rows retired f masks init quiet actions notInit (by simpa only [← leader] using result)⟩
    · first | cases more | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)


theorem cleanup_rows {s u : KernelState} {tid task work answers r es}
    (old : Rows s.external) (waits : GateWaits s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task)
    (stage : work.stage = .cleanup)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Rows u.external := by
  apply stage_rows (A := fun k => Rows k ∧ GateWaits k) ⟨old,waits⟩ _ current found _ ran done_
  · rintro k id start count perm kind ⟨masks, gates⟩
    refine ⟨masks.grow id start count perm kind, ?_⟩
    unfold StackGrowth.grow; split <;> exact gates.of_tasks rfl
  rintro ctx last v ⟨prior, gates⟩ selected owner raw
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
    exact ⟨rfl, (prior.memory frame).exiting tid _⟩
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact ⟨rfl, prior.exiting tid _⟩
    · obtain ⟨_, mid, cleanup, raw⟩ := run_bind_ok raw
      have frame := MemoryFrame.exitCleanup gates cleanup
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact ⟨rfl, (prior.memory frame).exiting tid _⟩

theorem release_rows {s u : KernelState} {tid task work answers r es}
    (mi : MachineInv s) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task)
    (stage : work.stage = .release)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Rows u.external := by
  apply stage_rows (A := fun k => Rows k ∧ OnlyVsockSockets k)
    ⟨Rows.of_fields mi.masks, mi.sockets⟩ _ current found _ ran done_
  · intro k id start count perm kind h
    refine ⟨h.1.grow id start count perm kind, ?_⟩
    unfold StackGrowth.grow
    split <;> exact h.2
  · rintro ⟨k, answers, events, growths, cpu⟩ last v h selected owner raw
    rw [VM.exit_release_run k tid task work none answers events growths cpu selected owner stage] at raw
    cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
    | error stop => rw [released] at raw; contradiction
    | ok pair =>
      obtain ⟨next, more⟩ := pair
      rw [released] at raw
      cases raw
      obtain ⟨tasks,groups⟩ := releaseDeparted (k := VM.finishExitStage k tid work .notify) h.2
        (LinuxUser.KernelData.releaseDepartedE_of_ok released)
      exact ⟨rfl, (h.1.exiting tid {work with stage := .notify}).tables tasks groups⟩

theorem exit_masks {s u : KernelState} {tid task work answers r es} (mi : MachineInv s) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  obtain ⟨child,old⟩ := mi.procs
  apply Rows.fields
  cases stage : work.stage with
  | cleanup => exact cleanup_rows (Rows.of_fields mi.masks) old.waits current found stage ran done_
  | release => exact release_rows mi current found stage ran done_
  | notify => exact notify_rows mi old current found phase stage ran done_

end ProvableZdr.Gate.Proof.MaskSteps
