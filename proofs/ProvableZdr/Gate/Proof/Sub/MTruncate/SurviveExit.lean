import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveWalk
import ProvableZdr.Gate.Proof.Machine.Fields.MasksExitStages

/-! Process survival through the exit stages.

Cleanup writes memory and the exiting task's row. Release drops descriptors and keeps the process
table. Notify retires the task and publishes its group (`finishProcess`). That can remove a
process in two ways: the exiting group is auto-reaped when its parent's SIGCHLD disposition is
`SIG_IGN` or carries `SA_NOCLDWAIT`, and an orphan is erased when the task table is empty. Neither
touches another process. For the exiting group itself, `ExitFacts` excludes both: its parent is
PID 1, PID 1's task is in namespace init, and init's dispositions are the empty map
(`InitActionsEmpty`). Each fact is a frame fact of `Departs`, so it holds wherever the exit code
reaches. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Procs

/-- Namespace init has no signal dispositions: every action is the default one. -/
def InitActionsEmpty (k : KernelData) : Prop :=
  ∀ p, k.process? .namespaceInit = some p → p.signalActions.isEmpty = true

/-- The facts that keep a publishing group in the table. -/
structure ExitFacts (k : KernelData) : Prop where
  parents : ChildParents k
  initParent : InitParent k
  init : ∀ t, k.task? pid1 = some t → t.process = .namespaceInit
  empty : InitActionsEmpty k

namespace ExitFacts

theorem departs {k u : KernelData} (old : ExitFacts k) (d : Departs k u) : ExitFacts u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pid g got other
    obtain ⟨g0, was, _, parent⟩ := d.groups pid g got
    rw [parent]
    exact old.parents pid g0 was other
  · intro g got
    obtain ⟨g0, was, _, parent⟩ := d.groups _ g got
    rw [parent]
    exact old.initParent g0 was
  · intro t got
    obtain ⟨t0, was, _, _, proc, _⟩ := d.tasks pid1 t got
    rw [proc]
    exact old.init t0 was
  · intro p got
    obtain ⟨p0, was, acts, _⟩ := d.groups _ p got
    rw [Std.TreeMap.isEmpty_eq_size_eq_zero, acts, ← Std.TreeMap.isEmpty_eq_size_eq_zero]
    exact old.empty p0 was

/-- No group has the exiting child thread as its parent. -/
theorem childless {k : KernelData} (facts : ExitFacts k) {tid : Tid} (child : tid ≠ pid1) :
    ∀ pid g, k.process? pid = some g → g.parentThread ≠ some tid := by
  intro pid g got
  by_cases init : pid = .namespaceInit
  · subst pid
    rw [facts.initParent g got]
    intro eq
    cases eq
  · rw [facts.parents pid g got init]
    exact fun eq => child (Option.some.inj eq).symm

end ExitFacts

theorem action_empty {p : Process} (empty : p.signalActions.isEmpty = true) (sig : Nat) :
    p.action sig = {} :=
  Std.TreeMap.getD_eq_fallback ((Std.TreeMap.isEmpty_iff_forall_not_mem.mp empty) _)

namespace Keeps

theorem retired (q : ProcessId) (k : KernelData) (tid : Tid) (pid : ProcessId) :
    Keeps q k (VM.retireExitTask k tid pid) := by
  have signal : Keeps q k (k.retireSignalTarget pid tid) := by
    unfold KernelData.retireSignalTarget
    split <;> first | exact refl _ _ | exact modifyProcess _ _ _ _
  have leader (v : KernelData) : Keeps q v (v.rememberLeader pid) := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split <;> first | exact refl _ _ | exact modifyProcess _ _ _ _
  intro mem
  unfold VM.retireExitTask
  split
  · exact leader _ (signal mem)
  · exact signal mem

end Keeps

/-- Notifying the parent of `pid` keeps every other process, and keeps `pid` when its parent is
PID 1 with the default SIGCHLD disposition. -/
private theorem prepare {q pid : ProcessId} {k u : KernelData} {b : Bool} (m : Present q k)
    (facts : ExitFacts k) (other : pid ≠ .namespaceInit)
    (ran : k.prepareParentNotification pid = .ok (u,b)) : Present q u := by
  by_cases same : pid = q
  · subst same
    unfold KernelData.prepareParentNotification at ran
    cases hit : k.process? pid with
    | none => simp [hit] at ran
    | some child =>
      have owner := facts.parents pid child hit other
      cases found : k.task? pid1 with
      | none => simp [hit, owner, found] at ran
      | some t =>
        have proc := facts.init t found
        cases parentAt : k.process? .namespaceInit with
        | none => simp [hit, owner, found, proc, parentAt] at ran
        | some p =>
          have act := action_empty (facts.empty p parentAt) Signal.SIGCHLD
          simp [hit, owner, found, proc, parentAt, act, Signal.SIG_IGN, Signal.SA_NOCLDWAIT] at ran
          repeat' first
            | (obtain ⟨rfl, _⟩ := ran; exact m)
            | (cases ran; exact m)
            | split at ran
  · unfold KernelData.prepareParentNotification at ran
    dsimp only [pure, bind, Except.bind] at ran
    repeat' first
      | contradiction
      | (cases ran
         first
          | exact m
          | exact Keeps.erase k same m
          | (split <;> first | exact m | exact Keeps.reap k same m))
      | split at ran

theorem finish {q pid : ProcessId} {k u : KernelData} {status notify : ExitStatus} {es}
    (m : Present q k) (facts : ExitFacts k) (other : pid ≠ .namespaceInit)
    (ran : k.finishProcess pid status notify = .ok (u,es)) : Present q u := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  let f := fun p : Process => {p with groupExit := some status, leaderExitStatus := some notify}
  have marked : ExitFacts (k.modifyProcess pid f) := by
    have back {x : ProcessId} {g : Process} (got : (k.modifyProcess pid f).process? x = some g) :
        ∃ g0, k.process? x = some g0 ∧ g.signalActions = g0.signalActions ∧
          g.parentThread = g0.parentThread := by
      rw [Procs.process?_modifyProcess] at got
      split at got
      · obtain ⟨g0, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact ⟨g0, by subst x; exact was, rfl, rfl⟩
      · exact ⟨g, got, rfl, rfl⟩
    refine ⟨?_, ?_, facts.init, ?_⟩
    · intro x g got off
      obtain ⟨g0, was, _, parent⟩ := back got
      rw [parent]
      exact facts.parents x g0 was off
    · intro g got
      obtain ⟨g0, was, _, parent⟩ := back got
      rw [parent]
      exact facts.initParent g0 was
    · intro p got
      obtain ⟨p0, was, acts, _⟩ := back got
      rw [Std.TreeMap.isEmpty_eq_size_eq_zero, acts, ← Std.TreeMap.isEmpty_eq_size_eq_zero]
      exact facts.empty p0 was
  cases run : (k.modifyProcess pid f).prepareParentNotification pid with
  | error err => rw [run] at ran; cases ran
  | ok pair =>
    obtain ⟨v, b⟩ := pair
    have kept := prepare (Keeps.modifyProcess q k pid f m) marked other run
    rw [run] at ran
    cases b <;> cases ran <;> exact kept

private theorem cleanup {q : ProcessId} {ctx last : Context} {v work clear tid task}
    (m : Present q ctx.kernel) (waits : GateWaits ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .cleanup) (raw : (Exit.advance work clear).run ctx = .ok (v,last)) :
    v = .exits ∧ Present q last.kernel := by
  have mem {k u : KernelData} (frame : Procs.MemoryFrame k u) (h : Present q k) : Present q u := by
    cases frame
    exact h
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
    have pm : Present q mid.kernel := mem frame m
    cases changeRow; cases finish
    exact ⟨rfl, pm⟩
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact ⟨rfl, m⟩
    · obtain ⟨_, mid, cleanup, raw⟩ := run_bind_ok raw
      have frame := MemoryFrame.exitCleanup waits cleanup
      have pm : Present q mid.kernel := mem frame m
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact ⟨rfl, pm⟩

private theorem release {q : ProcessId} {ctx last : Context} {v work clear tid task}
    (m : Present q ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (stage : work.stage = .release) (raw : (Exit.advance work clear).run ctx = .ok (v,last)) :
    v = .exits ∧ Present q last.kernel := by
  obtain ⟨k, answers, events, growths, cpu⟩ := ctx
  rw [VM.exit_release_run k tid task work clear answers events growths cpu selected owner stage] at raw
  cases released : (VM.finishExitStage k tid work .notify).releaseDeparted [task] with
  | error stop => rw [released] at raw; contradiction
  | ok next =>
    rw [released] at raw
    cases raw
    obtain ⟨_, groups⟩ := MaskSteps.releaseDeparted (k := VM.finishExitStage k tid work .notify)
      sockets (KernelData.releaseDepartedE_of_ok released)
    exact ⟨rfl, Keeps.of_processes groups m⟩

private theorem notify {q : ProcessId} {ctx last : Context} {out work clear tid task}
    (m : Present q ctx.kernel) (facts : ExitFacts ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (child : tid ≠ pid1) (group : task.process ≠ .namespaceInit)
    (stage : work.stage = .notify) (ran : (Exit.advance work clear).run ctx = .ok (out,last)) :
    out = .exits ∧ Present q last.kernel := by
  unfold Exit.advance at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by
    simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  rw [stage] at ran
  dsimp only at ran
  let retired := VM.retireExitTask ctx.kernel tid task.process
  have departed := (Departs.retired ctx.kernel tid task.process child).1
  have facts' : ExitFacts retired := facts.departs departed
  have m' : Present q retired := Keeps.retired q ctx.kernel tid task.process m
  have childless : retired.childrenOf tid = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨pid, g⟩ member
    letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
    have hit : retired.process? pid = some g := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    simp [facts'.childless child pid g hit]
  obtain ⟨kernel, c3, reparented, rest⟩ := run_bind_ok ran
  have plain := reparent_run retired tid task ctx group childless
  obtain ⟨eq3, eq4⟩ : kernel = retired ∧ c3 = ctx := by
    have both := reparented.symm.trans plain
    injection both with both
    injection both with first second
    exact ⟨first, second⟩
  rw [eq3, eq4] at rest
  clear eq3 eq4 reparented plain
  split at rest
  · obtain ⟨_, c4, set, tail⟩ := run_bind_ok rest
    cases set
    cases tail
    exact ⟨rfl, m'⟩
  · obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
    split at more
    · obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
      obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
      cases set
      cases tail
      obtain ⟨final, events⟩ := pair
      have done := run_liftM_gap finished
      exact ⟨rfl, finish m' facts' group done⟩
    · first
        | cases more
        | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-- One exit stage of a child thread keeps every process. -/
theorem stage {q : ProcessId} {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool}
    {out : Outcome} {tid : Tid} {cur : Task}
    (m : Present q ctx.kernel) (facts : ExitFacts ctx.kernel) (waits : GateWaits ctx.kernel)
    (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (got : ctx.kernel.task? tid = some cur)
    (child : tid ≠ pid1) (group : cur.process ≠ .namespaceInit)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : out = .exits ∧ Present q last.kernel := by
  cases st : work.stage with
  | cleanup => exact cleanup m waits current got st ran
  | release => exact release m sockets current got st ran
  | notify => exact notify m facts current got child group st ran

/-- An exit-stage reply of a child thread keeps every process. -/
theorem reply {s u : KernelState} {q : ProcessId} {tid task work answers r es}
    (m : Present q s.external) (facts : ExitFacts s.external) (waits : GateWaits s.external)
    (sockets : OnlyVsockSockets s.external)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (child : tid ≠ pid1) (group : task.process ≠ .namespaceInit)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Present q u.external := by
  obtain ⟨last, accepted, eq⟩ := runOutcome_ok ran
  have kept : r.outcome = .exits ∧ Present q last.kernel := by
    refine retry_exit (P := fun k => Present q k ∧ ExitFacts k ∧ GateWaits k ∧ OnlyVsockSockets k ∧
        k.current = some tid ∧ k.task? tid = some task)
      (Q := fun v k => v = .exits ∧ Present q k) ?_
      (fun h run => stage h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 child group run)
      ⟨m, facts, waits, sockets, current, found⟩ accepted
    intro k id start count perm kind h
    have quiet := Quiet.grow k id start count perm kind
    refine ⟨Keeps.of_quiet quiet h.1, h.2.1.departs (Departs.of_quiet quiet), h.2.2.1.of_tasks quiet.tasks,
      fun sid sock got => h.2.2.2.1 sid sock (by rw [← KernelFrame.grow_socket k id start count perm kind sid]; exact got),
      quiet.current.trans h.2.2.2.2.1, ?_⟩
    simpa only [KernelData.task?, quiet.tasks] using h.2.2.2.2.2
  rw [(completeSyscall_exits kept.1 done_).1, eq]
  exact kept.2

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
