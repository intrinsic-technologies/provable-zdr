import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReleaseWalk
import ProvableZdr.Gate.Proof.Files.ReleaseTables

/-! The exec caller keeps its filesystem context: the task at the caller's TID after an
accepted `execve` reply names a context with the same contents as before
(`exec_caller_fs`). -/

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Task `tid` names filesystem context `fs`. -/
def FsAt (k : KernelData) (tid : Tid) (fs : FsContext) : Prop :=
  ∃ t, k.task? tid = some t ∧ k.fsContext? t.fsContext = some fs

private theorem fsCompare (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFsContextId.ord]

local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros; simp only [fsCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

private theorem fsId_ext : ∀ a b : FsContextId, a.val = b.val → a = b := by
  rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl

/-- Release of a departing task keeps every filesystem context that a live task names. -/
theorem release_keeps_fs {k u : KernelData} {task : Task} {es c fs} (free : VM.NoKvm k)
    (net : OnlyVsockSockets k) (held : ((Released.live k).any fun p => p.2.fsContext == c) = true)
    (lookup : k.fsContext? c = some fs) (ran : k.releaseDepartedE [task] = .ok (u, es)) :
    u.fsContext? c = some fs := by
  let A (g : KernelData) := VM.NoKvm g ∧ OnlyVsockSockets g ∧ g.fsContext? c = some fs
  have one {g v : KernelData} {fd events} (h : A g) (step : g.releaseOpenFileE fd = .ok (v, events)) :
      A v := by
    obtain ⟨free', socks⟩ := KernelFrame.release_file_devices h.1 h.2.1 step
    have fields := (privconst% ProvableZdr.Gate.Proof.Files.ReleaseTables ProvableZdr.Gate.Proof.Files.one_tables)
      h.2.1 step
    have same : v.fsContexts = g.fsContexts := congrArg (fun p => p.2.2) fields
    exact ⟨free', socks, by simpa only [KernelData.fsContext?, same] using h.2.2⟩
  have rules : KernelFrame.ReleaseRules k A := by
    constructor
    · intro g h id f
      exact ⟨⟨h.1.files, h.1.vms⟩, h.2.1, h.2.2⟩
    · intro g h time last eq
      rcases eq with rfl | rfl <;> exact ⟨⟨h.1.files, h.1.vms⟩, h.2.1, h.2.2⟩
    · rintro g fd h ⟨v, events⟩ step
      obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok step
      exact one h rfl
    · rintro g fd h ⟨v, events⟩ step
      exact one h step
    · intro g h t sp ft fs' _ _ contexts
      rcases contexts with rfl | ⟨rfl, unused⟩
      · exact ⟨⟨h.1.files, h.1.vms⟩, h.2.1, h.2.2⟩
      · refine ⟨⟨h.1.files, h.1.vms⟩, h.2.1, ?_⟩
        have apart : t.fsContext ≠ c := by
          intro same
          rw [← same] at held
          rw [held] at unused
          cases unused
        have old := h.2.2
        simp only [KernelData.fsContext?, Std.TreeMap.get?_eq_getElem?] at old ⊢
        rw [Std.TreeMap.getElem?_erase]
        split
        · rename_i hit
          rw [fsCompare] at hit
          exact absurd (fsId_ext _ _ (Nat.compare_eq_eq.mp hit)) apart
        · exact old
  exact (KernelFrame.release_fold rules ⟨free, net, lookup⟩ ran).2.2

/-! ### Completion keeps filesystem contexts -/

/-- The filesystem-context table and the context each task names. -/
structure FsKept (k u : KernelData) : Prop where
  contexts : u.fsContexts = k.fsContexts
  tasks : ∀ id, (u.task? id).map Task.fsContext = (k.task? id).map Task.fsContext

namespace FsKept

theorem refl (k : KernelData) : FsKept k k := ⟨rfl, fun _ => rfl⟩

theorem trans {a b c : KernelData} (ab : FsKept a b) (bc : FsKept b c) : FsKept a c :=
  ⟨bc.contexts.trans ab.contexts, fun id => (bc.tasks id).trans (ab.tasks id)⟩

theorem modifyTask (k : KernelData) (id f) (eq : ∀ t, (f t).fsContext = t.fsContext) :
    FsKept k (k.modifyTask id f) := by
  refine ⟨rfl, fun q => ?_⟩
  rw [task?_modifyTask]
  split
  · subst q
    simp only [Option.map_map, Function.comp_def, eq]
  · rfl

theorem setTask (k : KernelData) (id : Tid) (t : Task) {b : Task} (found : k.task? id = some b)
    (eq : t.fsContext = b.fsContext) : FsKept k (k.setTask id t) := by
  refine ⟨rfl, fun q => ?_⟩
  rw [task?_setTask]
  split
  · subst q
    simp only [found, Option.map_some, eq]
  · rfl

theorem modifyProcess (k : KernelData) (id f) : FsKept k (k.modifyProcess id f) :=
  ⟨rfl, fun _ => rfl⟩

theorem current (k : KernelData) (t : Option Tid) : FsKept k {k with current := t} :=
  ⟨rfl, fun _ => rfl⟩

theorem pending (k : KernelData) (x) : FsKept k {k with pendingExecs := x} :=
  ⟨rfl, fun _ => rfl⟩

/-- A staged group exit changes task phases, signals and process rows only. -/
theorem group_exit (k : KernelData) (pid proc status members) :
    FsKept k (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  apply FsKept.trans _ (current _ _)
  apply List.foldlRecOn (motive := FsKept k)
  · exact (pending _ _).trans (modifyProcess _ _ _)
  · rintro v prior ⟨tid, task⟩ _
    have retarget := Procs.retarget_invariant (FsKept k)
      (fun v id h => h.trans (modifyTask v id _ (fun _ => rfl))) v tid task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' first
        | exact retarget.trans (modifyTask _ _ _ (fun _ => rfl))
        | refine FsKept.trans ?_ (modifyProcess _ _ _)
        | split

theorem dequeue {k : KernelData} {id t} (found : k.task? id = some t) (info : Signal.Info) :
    FsKept k (Files.dequeueSignal k id t info) := by
  unfold Files.dequeueSignal
  refine FsKept.trans ?_ (modifyTask _ _ _ (fun _ => rfl))
  split
  · exact setTask _ _ _ found rfl
  · exact modifyProcess _ _ _

theorem fatal {s u : KernelState} {pid status es out}
    (ready : Files.DeliveryReady s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    FsKept s.external u.external := by
  by_cases init : pid = .namespaceInit
  · subst pid
    exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init) ready.root ran).elim
  obtain ⟨task, found, identity⟩ := Option.map_eq_some_iff.mp ready.init
  have permitted : pid.requireNotGlobalInit s.external.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  rw [Files.fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  cases group : s.external.process? pid with
  | some g =>
    rw [_root_.ProvableZdr.Gate.Proof.fatal_with_peer _ _ group (Procs.fatal_has_peer found identity init)
      permitted] at ran
    cases ran
    exact group_exit _ _ _ _ _
  | none =>
    have missing (c : Syscalls.Context) (same : c.kernel = s.external) :
        (Syscalls.Exit.fatal pid status).run c = .error (.invariant "an exiting thread group is missing") := by
      unfold Syscalls.Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, same, permitted,
        Syscalls.liftRequire, StateT.run_pure, Files.commit_group_eq, group]
      rfl
    simp only [Syscalls.runOutcome, missing {kernel := s.external, answers := []} rfl] at ran
    contradiction

theorem scan {k u : KernelData} (sc : KernelFrame.Scan k u) : FsKept k u := by
  induction sc with
  | refl => exact .refl _
  | clearWake => exact modifyTask _ _ _ (fun _ => rfl)
  | dequeue _ row info => exact dequeue row info
  | fatal ready ran => exact fatal ready ran
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem page_fs {k k' : KernelData} {id page} (h : k.copyFilePage id page = some k') :
    k'.fsContexts = k.fsContexts := by
  unfold KernelData.copyFilePage at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := h
  rfl

private theorem pages_fs (k : KernelData) (id : AddressSpaceId) (address length : Nat) :
    (k.copyFilePages id address length).fsContexts = k.fsContexts := by
  unfold KernelData.copyFilePages
  split
  · rfl
  · generalize address / KernelData.pageSize = page
    generalize BackingStore.pagesSpanned address length = pages
    induction pages generalizing k page with
    | zero => rfl
    | succ n ih =>
      unfold KernelData.copyFilePages.go
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · cases hc : k.copyFilePage id page with
            | none => simpa [hc] using ih k (page + 1)
            | some k1 => simpa [hc] using (ih k1 (page + 1)).trans (page_fs hc)

theorem copy {k u : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some u) : FsKept k u := by
  have tasks := (Contracts.Attempt.copyToUser_frame ok).1.tasks
  refine ⟨?_, fun id => by simp only [KernelData.task?, tasks]⟩
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨t, _, space, _, backing, _, rfl⟩ := ok
  exact pages_fs k t.space addr bytes.length

private theorem refresh {s u : KernelState} {tid es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) : FsKept s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases checked : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [checked] at step; cases stop <;> contradiction
  | ok k =>
    rw [checked] at step
    cases step
    unfold Rseq.refreshIfNotified at checked
    split at checked
    · apply Files.refresh_relation FsKept FsKept.refl FsKept.trans _ _ _ checked
      · intro k u addr bytes ok
        exact copy ok
      · exact fun _ _ => modifyTask _ _ _ (fun _ => rfl)
      · exact fun _ _ => modifyTask _ _ _ (fun _ => rfl)
    · cases checked; exact .refl _

theorem delivery {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) : FsKept s.external u.external := by
  obtain ⟨v, events, sc, ret⟩ := KernelFrame.delivery_end ready ran
  exact (scan sc).trans (refresh ret)

/-- Completing an exec installs the user context and delivers pending signals. -/
theorem complete {p s u t es ip sp} {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel)
    (out : r.outcome = .executes ip sp)
    (step : Engine.completeSyscall p s t r = .next u es) : FsKept r.kernel u.external := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  split at step <;> try contradiction
  exact delivery ready step

end FsKept
end ProvableZdr.Gate.Proof.Sub.ChildExec

/-! ### The exec handler keeps the caller's filesystem context -/

namespace ProvableZdr.Gate.Proof.Procs.ExecCall
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Execs

private abbrev ExecFs (tid : Tid) (fs : FsContext) (out : Outcome) (u : KernelData) : Prop :=
  ∀ ip sp, out = .executes ip sp → Sub.ChildExec.FsAt u tid fs

private theorem fatalExits {ctx last : Context} {file out tid caller child}
    (h : HandlerState child ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
      .ok (out,last)) : out = .exits :=
  ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExecComplete ProvableZdr.Gate.Proof.Procs.ExecCall.fatal)
    h current found off ran).2.1

set_option maxHeartbeats 3200000 in
/-- `Execve.complete` installs the new task with the caller's filesystem context, and the release
of the old image keeps that context because the new task holds it. -/
private theorem fsComplete {ctx last : Context} {tid task entry child work out fs}
    (h : HandlerState child ctx.kernel) (net : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1)
    (lookup : ctx.kernel.fsContext? task.fsContext = some fs)
    (ran : (Execve.complete work).run ctx = .ok (out,last)) : ExecFs tid fs out last.kernel := by
  have leader := congrArg ProcessId.leaderTid (h.facts.leaders tid task found)
  change task.process.leaderTid = tid at leader
  unfold Execve.complete at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by simpa [KernelData.currentTask?, current, found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  have ran := Walk.run_unless ran
  simp only [leader, beq_self_eq_true, ite_true] at ran
  obtain ⟨_, c3, set, ran⟩ := run_bind_ok ran
  obtain ⟨v4, c4, cleaned, ran⟩ := run_bind_ok ran
  have cleaned' : (Exit.cleanup tid task (Exit.mmShared c3.kernel tid task)).run c3 = .ok ((),c4) := by
    cases set; exact cleaned
  have start : HandlerState child c3.kernel ∧ c3.kernel.task? tid = some {task with threadOrder := 0} := by
    cases set
    apply beforeCleanup h off found ph <;> rfl
  have sel3 : c3.kernel.current = some tid := by cases set; rfl
  have fs3 : c3.kernel.fsContexts = ctx.kernel.fsContexts := by cases set; rfl
  have frame := MemoryFrame.exitCleanup start.1.facts.waits cleaned'
  have carry {u : KernelData} (fr : MemoryFrame c3.kernel u) : u.current = some tid ∧
      u.task? tid = some {task with threadOrder := 0} ∧ u.fsContexts = c3.kernel.fsContexts := by
    cases fr; exact ⟨sel3, start.2, rfl⟩
  obtain ⟨cur4, row4, fs4⟩ := carry frame
  have h4 : HandlerState child c4.kernel := start.1.memory frame
  have net3 : OnlyVsockSockets c3.kernel := by cases set; exact fun id sock hit => net id sock hit
  have net4 : OnlyVsockSockets c4.kernel := Files.exit_cleanup_protocols _ _ _ net3 cleaned'
  obtain ⟨_, c5, modded, ran⟩ := run_bind_ok ran
  obtain ⟨tid', task4, sel4, hit4, eq5⟩ := run_modifyCurrentTask modded
  obtain rfl : tid' = tid := Option.some.inj (sel4.symm.trans cur4)
  obtain rfl : task4 = {task with threadOrder := 0} := Option.some.inj (hit4.symm.trans row4)
  let clean := Rseq.clear {{task with threadOrder := 0} with robustHead := 0, clearChildTid := 0}
  have regs := row_rseq h4.facts.tasks hit4
  have h5 : HandlerState child c5.kernel := by
    rw [eq5]
    exact h4.setTask hit4 clean (by simp only [rowView, clean, Rseq.clear, regs.1, regs.2]; rfl) rfl rfl
  have sel5 : c5.kernel.current = some tid' := by rw [eq5]; exact sel4
  have row5 : c5.kernel.task? tid' = some clean := by rw [eq5,task?_setTask,ite_eq_left rfl]
  have net5 : OnlyVsockSockets c5.kernel := by rw [eq5]; exact fun id sock hit => net4 id sock hit
  have fs5 : c5.kernel.fsContexts = ctx.kernel.fsContexts := by rw [eq5]; exact fs4.trans fs3
  intro ip sp executes
  have died (stop : out = .exits) : False := by rw [stop] at executes; cases executes
  cases work with
  | killed file _ => exact (died (fatalExits h5 sel5 row5 off ran)).elim
  | install file executable input choice layout stackLimit interpreter =>
    dsimp only at ran
    obtain ⟨failed,c6,asked,ran⟩ := run_bind_ok ran
    have same6 := reads_allocationFailed _ asked
    cases failed with
    | true =>
      simp only [ite_true] at ran
      exact (died (fatalExits (same6 ▸ h5) (same6 ▸ sel5) (same6 ▸ row5) off ran)).elim
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      have ran := Transfers.run_get_bind ran
      obtain ⟨files,c7,gotTable,ran⟩ := run_bind_ok ran
      rw [(Transfers.run_getFileTable gotTable).1] at ran
      obtain ⟨proc,c8,gotProc,ran⟩ := run_bind_ok ran
      have same8 := reads_getProcess gotProc
      obtain ⟨cur9,c9,gotCur,ran⟩ := run_bind_ok ran
      have at9 := (run_getCurrentTask gotCur).2
      obtain ⟨uc10,c10,liftedc10,ran⟩ := run_bind_ok ran
      have released := KernelData.releaseDepartedE_of_ok (run_liftM_gap_ok liftedc10).1
      obtain ⟨_,c10',setRunc10,tailc10⟩ := run_bind_ok ran
      rw [setReleased_run] at setRunc10
      cases setRunc10
      cases tailc10
      have row6 : c6.kernel.task? tid' = some clean := same6 ▸ row5
      have sel6 : c6.kernel.current = some tid' := same6 ▸ sel5
      rw [same8] at at9
      simp only [KernelData.currentTask?,sel6,Option.bind_some,row6,Option.some.injEq] at at9
      subst cur9
      let sourceOfRelease {k : KernelData} {t : Task} {u events}
          (_ : k.releaseDepartedE [t] = .ok (u, events)) := k
      let built := sourceOfRelease released
      have free6 : VM.NoKvm c6.kernel := (same6 ▸ h5).noKvm
      have freeB : VM.NoKvm built := ⟨free6.files, free6.vms⟩
      have netB : OnlyVsockSockets built := fun id sock hit => net5 id sock (same6 ▸ hit)
      obtain ⟨fresh, atB, keeps, alive⟩ : ∃ fresh, built.task? tid' = some fresh ∧
          fresh.fsContext = task.fsContext ∧ fresh.holdsResources = true := by
        cases hb : built.task? tid' with
        | none =>
          simp [built, sourceOfRelease, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert_self] at hb
        | some fresh =>
          simp only [built, sourceOfRelease, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hb
          subst hb
          exact ⟨_, rfl, rfl, by simp [Task.holdsResources, Task.exitWork]⟩
      have heldB : ((Released.live built).any fun p => p.2.fsContext == task.fsContext) = true := by
        apply List.any_eq_true.mpr
        refine ⟨(tid', fresh), List.mem_filter.mpr
          ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, alive⟩, by simp [keeps]⟩
        simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using atB
      have lookB : built.fsContext? task.fsContext = some fs := by
        change c6.kernel.fsContext? task.fsContext = some fs
        simpa only [KernelData.fsContext?, same6, fs5] using lookup
      have kept := Sub.ChildExec.release_keeps_fs freeB netB heldB lookB released
      have tasksAfter := (KernelFrame.release_spaces freeB netB released).tasks
      refine ⟨fresh, ?_, ?_⟩
      · simpa only [KernelData.task?, tasksAfter] using atB
      · rw [keeps]; exact kept

set_option maxHeartbeats 3200000 in
private theorem fsExecute {k : KernelData} {tid task raw entry child fs} (h : HandlerState child k)
    (net : OnlyVsockSockets k) (current : k.current = some tid) (found : k.task? tid = some task)
    (phase : task.phase = .syscall entry) (off : tid ≠ pid1)
    (lookup : k.fsContext? task.fsContext = some fs) :
    Outcomes (fun g => g = k) (ExecFs tid fs) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have h1 : HandlerState child refreshed := h.setTask found _ (by
    obtain ⟨_,flag⟩ := row_rseq h.facts.tasks found
    change rowView (Rseq.scheduleRefresh task) = _
    unfold rowView Rseq.scheduleRefresh
    simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  have h1L : HandlerState child cleared := h.setTask found _ rfl rfl rfl
  have ret0 (v) : ∀ g, g = k → ExecFs tid fs (.returns v) g := fun _ _ _ _ bad => nomatch bad
  have ret1 (v) : ∀ g, g = refreshed → ExecFs tid fs (.returns v) g := fun _ _ _ _ bad => nomatch bad
  have retL (_ : task.credentials.processLimitFlag = .possible) (v) : ∀ g, g = cleared → ExecFs tid fs (.returns v) g := fun _ _ _ _ bad => nomatch bad
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) :
      Outcomes (fun g => g = refreshed) (ExecFs tid fs) (Execve.complete work) := by
    intro ctx last out same run
    have row : refreshed.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
      simp only [refreshed, task?_setTask, ite_true]
    exact fsComplete (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (same ▸ h1)
      (by rw [same]; exact fun id sock hit => net id sock hit) (current1 _ same) (same ▸ row) phase off
      (by rw [same]; exact lookup) run
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members h.facts.leaders found]; simp
  intro ctx last out start ran
  exact Outcomes.execute (T := ExecFs tid fs) (raw := raw) current found peersEmpty ret0 retL ret1 leaf
    start ran

private theorem driverExec {op : SysM Outcome} {ctx last : Context} {ip sp}
    (ran : (withDriverReleaseOnReturn op).run ctx = .ok (.executes ip sp, last)) :
    op.run ctx = .ok (.executes ip sp, last) := by
  unfold withDriverReleaseOnReturn at ran
  obtain ⟨out,mid,step,tail⟩ := run_bind_ok ran
  cases out
  case returns v =>
    obtain ⟨task,c1,got,after⟩ := run_bind_ok (a := getCurrentTask)
      (f := fun t => Driver.releaseUnheld t.space >>= fun _ => pure (Outcome.returns v)) tail
    obtain ⟨_,c2,sweep,finish⟩ := run_bind_ok (a := Driver.releaseUnheld task.space)
      (f := fun _ => pure (Outcome.returns v)) after
    cases (Prod.mk.inj (Except.ok.inj finish)).1
  case executes ip' sp' =>
    cases tail
    exact step
  all_goals cases tail

/-- A successful `execve` handler run that installs an image leaves task `tid` naming the
filesystem context its caller named. -/
theorem fsDispatch {s : KernelState} {tid r answers child fs}
    (mi : MachineInv s) (old : Facts s.external child) (c : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber c.entry.context = 59)
    (lookup : s.external.fsContext? c.task.fsContext = some fs)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ∀ ip sp, r.outcome = .executes ip sp → Sub.ChildExec.FsAt r.kernel tid fs := by
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup c
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have listed := regs.1.allowed
    rw [nr] at listed; exact absurd listed (by decide)
  rw [nr] at ran
  unfold Syscalls.execute at ran
  have which : catalog.lookup 59 = some (fun raw => growingStacks (Execve.execute raw)) := rfl
  rw [which] at ran
  obtain ⟨last,run,eq⟩ := runOutcome_ok ran
  rw [eq]
  intro ip sp out
  rw [out] at run
  have body := driverExec run
  exact retry_exit (P := fun k => HandlerState child k ∧ OnlyVsockSockets k ∧ k.current = some tid ∧
      k.task? tid = some c.task ∧ k.fsContexts = s.external.fsContexts)
    (Q := ExecFs tid fs)
    (fun k id addr n perm kind h => by
      refine ⟨h.1.grow .., ?_⟩
      unfold StackGrowth.grow
      split <;> exact h.2)
    (fun h one => fsExecute h.1 h.2.1 h.2.2.1 h.2.2.2.1 ph off
      (by simpa only [KernelData.fsContext?, h.2.2.2.2] using lookup) rfl one)
    ⟨.of_machine mi old, mi.sockets, cur, found, rfl⟩ body ip sp rfl

end ProvableZdr.Gate.Proof.Procs.ExecCall

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Kernel-frame item (10): an executing reply keeps the filesystem context of the caller. This is
the `exec_caller_fs` premise of `Extra.ChildTrack.exec_rootCwd`. -/
theorem exec_caller_fs {h s w answers u es tid t fs} (_ : Invariant installed h s w) (mi : MachineInv s)
    (_ : tid ≠ pid1) (step : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) (found : s.external.task? tid = some t)
    (lookup : s.external.fsContext? t.fsContext = some fs) :
    ∃ t', u.external.task? tid = some t' ∧ u.external.fsContext? t'.fsContext = some fs := by
  obtain ⟨call, r, ip, sp, _, nr, run, out, done_⟩ := KernelFrame.executed_handler mi step hit found
  obtain rfl := Option.some.inj ((pendingSyscall_lookup call).2.1.symm.trans found)
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨t1, row, held⟩ := Procs.ExecCall.fsDispatch mi facts call nr lookup run ip sp out
  have after := KernelFrame.childExecveFilesFilters mi call nr run
  have kept := FsKept.complete after.1.1.ready out done_
  have task := kept.tasks tid
  rw [row, Option.map_some] at task
  obtain ⟨t', got, same⟩ := Option.map_eq_some_iff.mp task
  exact ⟨t', got, by simpa only [KernelData.fsContext?, kept.contexts, same] using held⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec
