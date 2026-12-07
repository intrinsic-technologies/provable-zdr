import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchExit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitSource

/-!
# The switch back to an engine in exit work

`ExitBack` (in `SwitchExit.lean`): the target is the engine in exit work, the outgoing task is PID 1
in user mode or none. The step parks PID 1 (if it runs) and selects the engine without installing a
context (`schedule_to_exiting`). It is a silent selected edge of the replay row.

- At an equal ledger the sink at the switch is the sink after the last selected edge
  (`ExitingSink`), and the new source has no paid exit (`exitEqualSource`).
- At a solo-paid ledger the old source's evidence at this very edge extends the prefix
  (`advancePaid`), and the new source is `paidSource`, with the exit stage's remaining reads at
  the new state (`ExitBackReady`).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A switch to a task in exit work from an idle processor or from a task in one of PID 1's
settled phases without a pending refresh: the outgoing task is parked if it runs in user mode, and
the target is selected with no context installed. -/
theorem schedule_to_exiting {j u : KernelState} {es tid t w}
    (found : j.external.task? tid = some t) (phase : t.phase = .exiting w)
    (other : j.external.current ≠ some tid) (clear : j.external.notifyingChild = none)
    (good : ∀ o ot, j.external.current = some o → j.external.task? o = some ot →
      GoodPhase ot.phase ∧ ot.rseq.isSome = ot.rseqNotify)
    (step : Engine.step P j (.schedule tid) = .next u es) :
    es = [] ∧ ∃ kernel, VM.Outgoing j kernel ∧ u.external = {kernel with current := some tid} := by
  obtain ⟨ref,registered,target⟩ := taskAt?_of_task? found
  have workFound : t.exitWork = some w := by simp [Task.exitWork,phase]
  cases active : j.external.current with
  | none =>
    rw [VM.engine_schedule_exiting j tid t w active clear found phase] at step
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj step
    exact ⟨rfl,j.external,.none active,rfl⟩
  | some o =>
    have same : o ≠ tid := fun eq => other (by rw [active,eq])
    simp only [Engine.step,active,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
    unfold Engine.schedule at step
    cases existsPeer : j.external.task? o with
    | none => simp [registered,target,active,same,phase,existsPeer] at step
    | some peer =>
      obtain ⟨ph,refresh⟩ := good o peer active existsPeer
      cases running : peer.phase with
      | user =>
        simp [registered,target,active,same,phase,existsPeer,running,workFound] at step
        by_cases shadow : (Machine.ThreadContext.capture j).inShadow = true
        · simp [shadow] at step
        by_cases debug : Machine.debugPending j = true
        · simp [shadow,debug] at step
        by_cases ring : j.CPL = 3
        · simp [shadow,debug,ring,VM.scheduleRefresh_eq refresh] at step
          obtain ⟨rfl,rfl⟩ := step
          exact ⟨rfl,_,.user active existsPeer running ring,rfl⟩
        · simp [shadow,debug,ring] at step
      | starting c a => rw [running] at ph; exact ph.elim
      | exiting _ => rw [running] at ph; exact ph.elim
      | exec => rw [running] at ph; exact ph.elim
      | interrupted _ _ => rw [running] at ph; exact ph.elim
      | syscall _ => simp [registered,target,active,same,phase,existsPeer,running,workFound] at step
      | trapped _ => simp [registered,target,active,same,phase,existsPeer,running,workFound] at step
      | blocked _ _ => simp [registered,target,active,same,phase,existsPeer,running,workFound] at step
      | parked _ => simp [registered,target,active,same,phase,existsPeer,running,workFound] at step

/-- The engine in exit work at an equal ledger: every next-source field of the extended row is its
old field or vacuous, and no solo exit is paid. -/
theorem exitEqualSource {run past j u solo t w} {e : Edge} (source : NextSource run past j solo)
    (row : u.external.task? run.tid = some t) (phase : t.phase = .exiting w)
    (task : u.external.task? run.tid = j.external.task? run.tid)
    (same : past.flatMap Edge.events = run.steps.flatMap Edge.events) (silent : e.events = []) :
    NextSource {run with steps := run.steps ++ [e]} past u solo := by
  have prior {t'} (found : u.external.task? run.tid = some t') : j.external.task? run.tid = some t' :=
    task.symm.trans found
  have atU {t'} (found : u.external.task? run.tid = some t') : t' = t :=
    Option.some.inj (found.symm.trans row)
  constructor
  · intro t' found live
    rw [atU found] at live
    simp [Task.exitWork,phase] at live
  · intro t' found active
    rw [atU found,phase] at active
    rcases active with nope | ⟨_,nope⟩ | ⟨_,nope⟩ <;> cases nope
  · intro pending
    obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task pending
    rw [atU found,phase] at ph
    cases ph
  · intro t' entry found waits
    rw [atU found,phase] at waits
    rcases waits with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
  · intro t' cause found ph
    rw [atU found,phase] at ph
    cases ph
  · intro t' found user
    rw [atU found,phase] at user
    rcases user with nope | ⟨_,nope⟩ <;> cases nope
  · intro t' w' found ph
    exact source.exitWork t' w' (prior found) ph
  · intro last status _ paid
    have sizes := congrArg List.length (same.symm.trans paid)
    simp [silent] at sizes
  · intro t' found live
    rw [atU found] at live
    simp [Task.exitWork,phase] at live
  · intro t' found live
    rw [atU found] at live
    simp [Task.exitWork,phase] at live

/-- The frame of a switch to the engine in exit work at a held state: the target is the
outstanding child, the outgoing task is PID 1 or none (`schedule_to_exiting`). -/
theorem switchBackFrame {h s w tid u es t wk} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : s.external.current ≠ some tid) (found : s.external.task? tid = some t)
    (exiting : t.phase = .exiting wk) (step : Engine.step P s (.schedule tid) = .next u es) :
    tid ≠ pid1 ∧ outstandingChild h = some tid ∧ es = [] ∧
      ∃ kernel, VM.Outgoing s kernel ∧ u.external = {kernel with current := some tid} := by
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  have member {x : Tid} {t : Task} (row : s.external.task? x = some t) :
      x = pid1 ∨ outstandingChild h = some x :=
    (inv.endpoint.refined.lifetime.domain.task x
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).imp_right Eq.symm
  have notPid1 : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨pt,atPid1,_,idle,_⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (atPid1.symm.trans found)
    simp [Task.exitWork,exiting] at idle
  have child : outstandingChild h = some tid := (member found).resolve_left notPid1
  have good : ∀ o ot, s.external.current = some o → s.external.task? o = some ot →
      GoodPhase ot.phase ∧ ot.rseq.isSome = ot.rseqNotify := by
    intro o ot cur row
    have isPid1 : o = pid1 := by
      rcases member row with gate | out
      · exact gate
      · rw [child] at out
        obtain rfl := Option.some.inj out
        exact (other cur).elim
    subst isPid1
    have settled := mi.pid1.settled ot row
    exact ⟨settled.phase,by simp [settled.rseq,settled.notify]⟩
  exact ⟨notPid1,child,schedule_to_exiting found exiting other facts.noNotification good step⟩

/-- At the switch back to the engine of a current replay row in exit work, with its committed
group status, the remaining reads of its exit stage hold at the new state: for cleanup its own
registrations and private address space, for release its private descriptors and a surviving
reader of the sink, for notification the final-thread facts. -/
def ExitBackReady : Prop :=
  ∀ {h j w i q run joint t work u es}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid → j.external.current ≠ some run.tid →
    j.external.task? run.tid = some t → t.phase = .exiting work →
    ((j.external.process? t.process).bind (·.groupExit)).getD work.status = work.status →
    Engine.step P j (.schedule run.tid) = .next u es → ExitReady u run.tid t work run.sink

/-- The release stage of `ExitBackReady`: the engine's private descriptors and a reader of the sink
outside them at the switch-back state. PID 1 keeps the read end before the engine's last selected
edge (`GateContract.preservesChildSink.retainsReader`, with this schedule as the later selected
edge); the engine holds only its inherited pipe ends and read-only model files (`ChildFds`)
(`ExitBackRelease`). -/
def ExitBackRelease : Prop :=
  ∀ {h j w i q run joint t work u es}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid → j.external.current ≠ some run.tid →
    j.external.task? run.tid = some t → t.phase = .exiting work → work.stage = .release →
    Engine.step P j (.schedule run.tid) = .next u es →
    ∃ table reader file, ChildReleaseFiles (LinuxUserProofs.VM.finishExitStage u.external run.tid work .notify)
      t table reader file run.sink

/-- The release reads see the open files, the KVM objects, the descriptor tables, and of each task
only its resource flag and its table. -/
theorem releaseRetask {k k' : KernelData} {task table reader f sink}
    (old : ChildReleaseFiles k task table reader f sink)
    (files : k'.openFiles = k.openFiles) (vms : k'.drivers.kvm = k.drivers.kvm) (tables : k'.fileTables = k.fileTables)
    (rows : ∀ id, (k'.task? id).map (fun t => (t.holdsResources, t.fileTable)) =
      (k.task? id).map (fun t => (t.holdsResources, t.fileTable))) :
    ChildReleaseFiles k' task table reader f sink := by
  obtain ⟨noKvm,found,endPoint,peer,privateTable,wait,tableFound,separate,plain⟩ := old
  refine ⟨⟨?_,?_⟩,?_,endPoint,?_,?_,wait,?_,separate,?_⟩
  · rw [files]; exact noKvm.files
  · rw [vms]; exact noKvm.vms
  · rw [files]; exact found
  · cases xs : k.tasks.toList.filter (·.2.holdsResources) with
    | nil => rw [xs] at peer; simp at peer
    | cons p rest =>
      have mem : p ∈ k.tasks.toList.filter (·.2.holdsResources) := by rw [xs]; exact .head _
      obtain ⟨row,holds⟩ := List.mem_filter.mp mem
      have atK : k.task? p.1 = some p.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row
      have r := rows p.1
      rw [atK,Option.map_some] at r
      obtain ⟨t',atK',same⟩ := Option.map_eq_some_iff.mp r
      simp only [Prod.mk.injEq] at same
      have mem' : (p.1,t') ∈ k'.tasks.toList.filter (·.2.holdsResources) :=
        List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atK',by simpa [same.1] using holds⟩
      cases ys : k'.tasks.toList.filter (·.2.holdsResources) with
      | nil => rw [ys] at mem'; simp at mem'
      | cons => rfl
  · apply List.any_eq_false.mpr
    rintro ⟨id,t'⟩ present eq
    obtain ⟨row,holds⟩ := List.mem_filter.mp present
    have atK' : k'.task? id = some t' := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row
    have r := rows id
    rw [atK',Option.map_some] at r
    obtain ⟨t0,atK,same⟩ := Option.map_eq_some_iff.mp r.symm
    simp only [Prod.mk.injEq] at same
    have mem : (id,t0) ∈ k.tasks.toList.filter (·.2.holdsResources) :=
      List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atK,by simpa [same.1] using holds⟩
    exact List.any_eq_false.mp privateTable (id,t0) mem (by simpa [same.2] using eq)
  · change k'.fileTables.get? _ = _
    rw [tables]; exact tableFound
  · intro p member opened hit sid
    rw [files] at hit
    exact plain p member opened hit sid

/-- The engine of a current replay row, in cleanup or release, has private descriptors and a
reader of its sink outside them at the source. `Exit.releaseFiles` reduces this to the engine's
image and table, its unheld exit work, and the reader: PID 1 keeps the read end while the engine
runs (`GateContract.preservesChildSink.retainsReader`). Also the `files` argument of
`continueCleanup`/`continueRelease` (`EngineReleaseFiles`). -/
def EngineReleaseFiles : Prop :=
  ∀ {h j w i q run joint t work}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid →
    j.external.task? run.tid = some t → t.phase = .exiting work → work.stage ≠ .notify →
    ∃ table reader file, ChildReleaseFiles (VM.finishExitStage j.external run.tid work .notify)
      t table reader file run.sink

/-- The switch back parks only PID 1, whose resource flag and table it keeps. -/
theorem exitBackRelease (files : EngineReleaseFiles) : ExitBackRelease := by
  intro h j w i q run joint t work u es inv src rec cur other found exiting stage step
  obtain ⟨_,_,_,kernel,outgoing,ext⟩ := switchBackFrame inv src other found exiting step
  obtain ⟨table,reader,file,old⟩ := files inv src rec cur found exiting (by rw [stage]; decide)
  refine ⟨table,reader,file,releaseRetask old ?_ ?_ ?_ ?_⟩
  · rw [ext]; cases outgoing <;> rfl
  · rw [ext]; cases outgoing <;> rfl
  · rw [ext]; cases outgoing <;> rfl
  · intro id
    rw [ext,VM.finishExitStage_task,VM.finishExitStage_task]
    change (if run.tid = id then (kernel.task? run.tid).map _ else kernel.task? id).map _ = _
    by_cases self : run.tid = id
    · subst self
      rw [if_pos rfl,if_pos rfl]
      rcases outgoing.task? run.tid with ⟨kept,_⟩ | ⟨_,cur,_⟩
      · rw [kept]
      · exact (other cur).elim
    · rw [if_neg self,if_neg self]
      rcases outgoing.task? id with ⟨kept,_⟩ | ⟨t₀,_,row₀,user,_,parked⟩
      · rw [kept]
      · rw [parked,row₀]
        simp [Task.holdsResources,Task.exitWork,user]

/-- Cleanup and notification reads at the switch-back state from the source facts; release from
`ExitBackRelease`. -/
theorem exitBackReady (release : ExitBackRelease) : ExitBackReady := by
  intro h j w i q run joint t work u es inv src rec cur other found exiting committed step
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨notPid1,_,_,kernel,outgoing,ext⟩ := switchBackFrame inv src other found exiting step
  have rowV (x : Tid) : u.external.task? x = kernel.task? x := by rw [ext]; rfl
  have targetRow : u.external.task? run.tid = some t := by
    rw [rowV]
    rcases outgoing.task? run.tid with ⟨kept,_⟩ | ⟨_,cur,_⟩
    · exact kept.trans found
    · exact (other cur).elim
  have groups : u.external.processes = j.external.processes := by rw [ext]; cases outgoing <;> rfl
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨robust,stores⟩ := src.extra.stop.exitWork _ _ found
    have store := stores work (by simp [Task.exitWork,exiting])
    have privateMM : Syscalls.Exit.mmShared u.external run.tid t = false := by
      apply List.any_eq_false.mpr
      rintro ⟨id,peer⟩ member
      by_cases self : id = run.tid
      · simp [self]
      · have rowU : u.external.task? id = some peer := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
        rw [rowV] at rowU
        rcases outgoing.task? id with ⟨kept,_⟩ | ⟨t₀,_,row₀,_,_,parked⟩
        · rw [kept] at rowU
          simp [KernelStop.separate_spaces inv mi self rowU found]
        · rw [parked] at rowU
          cases rowU
          simp [KernelStop.separate_spaces inv mi self row₀ found]
    simpa only [ExitReady,stage] using
      (show work.childTidStore = none ∧ t.robustHead = 0 ∧
        Syscalls.Exit.mmShared u.external run.tid t = false from ⟨store,robust,privateMM⟩)
  | release =>
    simpa only [ExitReady,stage] using release inv src rec cur other found exiting stage step
  | notify =>
    have afterProcs := Procs.Facts.schedule facts mi.childCalls.gate.noExec
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step
    have afterCode : ((u.external.process? t.process).bind (·.groupExit)).getD work.status = work.status := by
      simpa only [KernelData.process?,groups] using committed
    simpa only [ExitReady,stage] using lastThreadOfProcs afterProcs notPid1 targetRow afterCode

/-- The switch back to the engine in exit work. -/
theorem exitBack (sinkFact : ExitingSink) (ready : ExitBackReady) : ExitBack := by
  intro h s w tid u es t wk inv src other found exiting step
  have mi := src.machine
  have held := src.extra.replay
  obtain ⟨_,facts⟩ := mi.procs
  have clear : s.external.notifyingChild = none := facts.noNotification
  have member {x : Tid} {t : Task} (row : s.external.task? x = some t) :
      x = pid1 ∨ outstandingChild h = some x :=
    (inv.endpoint.refined.lifetime.domain.task x
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).imp_right Eq.symm
  obtain ⟨notPid1,child,silent,kernel,outgoing,ext⟩ := switchBackFrame inv src other found exiting step
  subst silent
  have rowV (x : Tid) : u.external.task? x = kernel.task? x := by rw [ext]; rfl
  have targetRow : u.external.task? tid = some t := by
    rw [rowV]
    rcases outgoing.task? tid with ⟨kept,_⟩ | ⟨_,cur,_⟩
    · exact kept.trans found
    · exact (other cur).elim
  have work (x : Tid) : (u.external.task? x).map Task.exitWork = (s.external.task? x).map Task.exitWork := by
    rw [rowV]
    rcases outgoing.task? x with ⟨kept,_⟩ | ⟨t₀,_,row₀,user,_,parked⟩
    · rw [kept]
    · rw [parked,row₀]
      simp [Task.exitWork,user]
  have groups : u.external.processes = s.external.processes := by rw [ext]; cases outgoing <;> rfl
  have procRow (x : Tid) : u.external.process? x.toProcessId = s.external.process? x.toProcessId := by
    simp only [KernelData.process?,groups]
  have pipes : u.external.pipes = s.external.pipes := by rw [ext]; cases outgoing <;> rfl
  have clearU : u.external.notifyingChild = none := by rw [ext]; cases outgoing <;> exact clear
  have nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [ext]; cases outgoing <;> rfl
  have bytes (pipe : PipeId) : Llama2c.pipeBytes u pipe = Llama2c.pipeBytes s pipe := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?,pipes]
  let e : Edge := ⟨s,.schedule tid,u,[]⟩
  have mon := monitorAtSilent (h := h) (e := e) rfl rfl nsm
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply retainedStepWith (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · exact fun x win => ignoredCut win (by rfl) (noDeliveryOfWork rfl (work x) (procRow x))
  · exact fun _ => rfl
  · intro x t' notInit row live _
    have sh := work x
    rw [row] at sh
    cases rowS : s.external.task? x with
    | none => rw [rowS] at sh; cases sh
    | some old =>
      have same : x = tid := by
        rcases member rowS with gate | out
        · exact (notInit gate).elim
        · rw [child] at out
          exact (Option.some.inj out).symm
      subst same
      rw [targetRow] at row
      cases row
      simp [Task.exitWork,exiting] at live
  · intro x lo picked
    have who : tid = x := beq_iff_eq.mp picked
    subst who
    exact child
  · intro i q run joint b req weights loaded past solo rec cur launch p source
    have same : run.tid = tid := Option.some.inj (cur.2.1.symm.trans child)
    subst same
    have picked : ChildSink.selected run.tid e = true := by simp [ChildSink.selected,e]
    have appended : appendSelected run e = {run with steps := run.steps ++ [e]} := by
      simp [appendSelected,picked]
    rw [appended]
    have task : u.external.task? run.tid = s.external.task? run.tid := targetRow.trans found.symm
    cases p.ledger with
    | equal log =>
      have output := sinkFact inv src rec cur found exiting step
      refine ⟨past,solo,⟨?_,?_,.equal ?_,p.ends⟩,exitEqualSource source targetRow exiting task log.symm rfl⟩
      · simpa only [List.append_nil] using p.history.snoc (e := e) ⟨clear,clearU⟩ picked step
          (.schedule solo rfl rfl (bytes run.sink).symm)
      · simpa [e,sinkAtEnd] using (bytes run.sink).trans (output.symm.trans p.sink)
      · simpa [e] using log
    | @ahead last status ran hit paid unseen pending =>
      have old := source.paid last status hit paid pending e rfl picked step
      obtain ⟨code,committed⟩ := old.work t wk found exiting
      subst status
      have extended := advancePaid (e := e) (code := wk.status) p source (by simp [paid]) (unseen wk.status)
        ⟨clear,clearU⟩ picked step
      refine ⟨past,solo,⟨extended.history,extended.sink,extended.ledger,extended.ends⟩,?_⟩
      have rd : ExitReady u run.tid t wk run.sink := ready inv src rec cur other found exiting committed step
      apply paidSource (run := {run with steps := run.steps ++ [e]}) (last := e) clearU targetRow exiting
        (by simp) ?_ rfl ?_ rd
      · simpa [e] using paid
      · simpa only [KernelData.process?,groups] using committed

end ProvableZdr.Gate.Proof.Extra.EngineReplay
