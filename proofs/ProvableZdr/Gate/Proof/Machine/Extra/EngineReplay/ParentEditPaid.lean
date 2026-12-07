import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentEdit
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkExit

/-!
# Paid exit evidence across an edit of PID 1's row

When PID 1's blocked row becomes parked and the clock moves, an exiting engine keeps its
solo-paid evidence. Away from the processor the old source's schedule probe transfers
(`awayPaid`). A selected exiting engine needs its stage's readiness on the edited tables: the
final-thread facts come from the process facts after the step, the private address space from the
old tables (`separate_spaces`), and the release descriptors from the old release reply.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- `readyOfReply` (NetworkExit.lean, private), copied. -/
private theorem readyOfReplyEdit {j tid t work sink status}
    (current : j.external.current = some tid) (row : j.external.task? tid = some t)
    (phase : t.phase = .exiting work) (site : ChildTerminal j (.reply []) tid sink status) :
    ExitReady j tid t work sink := by
  cases site with
  | queued idle _ _ _ => rw [current] at idle; contradiction
  | work found ph reply =>
    cases Option.some.inj (row.symm.trans found)
    cases Task.Phase.exiting.inj (phase.symm.trans ph)
    obtain ⟨code,_,ready⟩ := reply [] rfl
    subst status
    exact ready

theorem memTasks {k : KernelData} {id : Tid} {q : Task} : (id, q) ∈ k.tasks.toList ↔ k.task? id = some q :=
  Std.TreeMap.mem_toList_iff_getElem?_eq_some

/-- The edited task table: PID 1's row replaced. -/
theorem task?_edit (k : KernelData) (τ) (p : Task) (id : Tid) :
    ({k with tasks := k.tasks.insert pid1 p, time := τ} : KernelData).task? id =
      if pid1 = id then some p else k.task? id :=
  task?_setTask k pid1 id p

theorem holds_of_live {t : Task} (live : t.exitWork = none) : t.holdsResources = true := by
  simp [Task.holdsResources,live]

/-- A selected engine in release keeps its release descriptors when PID 1's live row changes. -/
theorem releaseFiles_edit {k : KernelData} {τ} {taskP p : Task} {tid : Tid} {work : Task.ExitWork}
    {task : Task} {table : FileTable} {reader : OpenFileId} {file : OpenFile} {sink : PipeId}
    (child : tid ≠ pid1) (foundP : k.task? pid1 = some taskP) (liveP : taskP.exitWork = none)
    (liveP' : p.exitWork = none) (table' : p.fileTable = taskP.fileTable)
    (old : ChildReleaseFiles (finishExitStage k tid work .notify) task table reader file sink) :
    ChildReleaseFiles (finishExitStage {k with tasks := k.tasks.insert pid1 p, time := τ} tid work .notify)
      task table reader file sink := by
  have taskU (id : Tid) : (finishExitStage {k with tasks := k.tasks.insert pid1 p, time := τ} tid work .notify).task? id =
      if pid1 = id then some p else (finishExitStage k tid work .notify).task? id := by
    rw [finishExitStage_task,finishExitStage_task,task?_edit,task?_edit]
    by_cases same : tid = id
    · subst id; simp [Ne.symm child,child]
    · by_cases init : pid1 = id <;> simp [same,init]
  have atS : (finishExitStage k tid work .notify).task? pid1 = some taskP := by
    rw [finishExitStage_task]; simp [child,foundP]
  have entry {id : Tid} {q : Task}
      (mem : (id,q) ∈ (finishExitStage {k with tasks := k.tasks.insert pid1 p, time := τ} tid work .notify).tasks.toList) :
      (id = pid1 ∧ q = p) ∨ (id,q) ∈ (finishExitStage k tid work .notify).tasks.toList := by
    have found := memTasks.mp mem
    rw [taskU] at found
    by_cases init : pid1 = id
    · subst id; simp at found; exact .inl ⟨rfl,found.symm⟩
    · simp only [init,if_false] at found; exact .inr (memTasks.mpr found)
  have pidU : (pid1,p) ∈ (finishExitStage {k with tasks := k.tasks.insert pid1 p, time := τ} tid work .notify).tasks.toList :=
    memTasks.mpr (by rw [taskU]; simp)
  refine ⟨⟨old.noKvm.files,old.noKvm.vms⟩,old.found,old.endPoint,?_,?_,old.wait,old.tableFound,old.separate,old.plain⟩
  · cases filtered : List.filter (fun x => x.2.holdsResources)
        (finishExitStage {k with tasks := k.tasks.insert pid1 p, time := τ} tid work .notify).tasks.toList with
    | nil => exact absurd (holds_of_live liveP') (by simpa using List.filter_eq_nil_iff.mp filtered _ pidU)
    | cons _ _ => rfl
  · apply List.any_eq_false.mpr
    rintro ⟨id,q⟩ member same
    obtain ⟨mem,holds⟩ := List.mem_filter.mp member
    rcases entry mem with ⟨rfl,rfl⟩ | old'
    · have prior : (pid1,taskP) ∈ List.filter (fun x => x.2.holdsResources) (finishExitStage k tid work .notify).tasks.toList :=
        List.mem_filter.mpr ⟨memTasks.mpr atS,holds_of_live liveP⟩
      have kept := List.any_eq_false.mp old.privateTable _ prior
      simp only [table'] at same
      exact kept same
    · exact List.any_eq_false.mp old.privateTable _ (List.mem_filter.mpr ⟨old',holds⟩) same

/-- The edited tables keep the engine's address space private. -/
theorem mmShared_edit {h s w} (inv : Invariant installed h s w) (mi : MachineInv s) {τ} {taskP p t : Task} {tid : Tid}
    (child : tid ≠ pid1) (foundP : s.external.task? pid1 = some taskP) (space : p.space = taskP.space)
    (row : s.external.task? tid = some t) :
    Syscalls.Exit.mmShared {s.external with tasks := s.external.tasks.insert pid1 p, time := τ} tid t = false := by
  apply List.any_eq_false.mpr
  rintro ⟨id,peer⟩ member hit
  have found := memTasks.mp member
  rw [task?_edit] at found
  simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at hit
  obtain ⟨⟨self,_⟩,shared⟩ := hit
  by_cases init : pid1 = id
  · subst id
    simp only [if_true,Option.some.injEq] at found
    subst peer
    exact KernelStop.separate_spaces inv mi (Ne.symm child) foundP row (space ▸ shared)
  · simp only [init,if_false] at found
    exact KernelStop.separate_spaces inv mi self found row shared

/-- A selected task is a row of the table, so with PID 1 off the processor and the engine a row,
the processor holds the engine or nothing. -/
theorem current_engine {k : KernelData} {child : Option Tid} (facts : Procs.Facts k child) {tid x : Tid} {t : Task}
    (other : tid ≠ pid1) (row : k.task? tid = some t) (off : k.current ≠ some pid1) (cur : k.current = some x) :
    x = tid := by
  have valid := facts.tasks
  have member : x ∈ k.tasks := by
    unfold KernelData.tasksValid at valid
    simp only [Bool.and_eq_true,cur,Option.all_some,Std.TreeMap.contains_iff_mem] at valid
    exact Std.TreeMap.contains_iff_mem.mp valid.1.1.1.1
  have engine := facts.domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))
  have selected := facts.domain.task x member
  rcases selected with rfl | same
  · exact (off cur).elim
  · exact Option.some.inj (same.trans (engine.resolve_left other).symm)

/-- The paid-exit evidence at the edited source. PID 1's old row is live, and its new row keeps
its address space and descriptor table and stays live. -/
theorem editPaid {h s w} (inv : Invariant installed h s w) (mi : MachineInv s) (stop : KernelStop h s)
    {run : ChildRun} {past : List Edge} {solo : KernelState} {τ} {taskP p : Task}
    (src : NextSource run past s solo) (child : run.tid ≠ pid1)
    (foundP : s.external.task? pid1 = some taskP) (liveP : taskP.exitWork = none) (liveP' : p.exitWork = none)
    (space : p.space = taskP.space) (table : p.fileTable = taskP.fileTable)
    (off : s.external.current ≠ some pid1)
    (facts : ∃ c, Procs.Facts {s.external with tasks := s.external.tasks.insert pid1 p, time := τ} c) :
    ∀ last status, run.steps.getLast? = some last →
      past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status] →
      PendingWork run.tid last.after status →
      ∀ e : Edge, e.before = {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}} →
        ChildSink.selected run.tid e = true →
        Engine.step P e.before e.decision = .next e.after e.events → PendingExitStep run last e status := by
  intro last status hit paid pending e atU picked accepted
  obtain ⟨_,procs⟩ := mi.procs
  have rowU : ({s.external with tasks := s.external.tasks.insert pid1 p, time := τ} : KernelData).task? run.tid =
      s.external.task? run.tid := by
    rw [task?_edit]; simp [Ne.symm child]
  cases row : s.external.task? run.tid with
  | none =>
    exact (absentSource (run := run) (past := past) (solo := solo)
      (j := {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}})
      (rowU.trans row) procs.noNotification).paid last status hit paid pending e atU picked accepted
  | some t =>
    cases work : t.exitWork with
    | none =>
      have seen : Event.exit run.tid.toProcessId status ∈ past.flatMap Edge.events := by
        rw [paid]
        exact List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))
      obtain ⟨x,mem,hit'⟩ := List.mem_flatMap.mp seen
      exact nomatch List.findSome?_eq_none_iff.mp (src.live t row work x mem) _ hit'
    | some wk =>
      have ph : t.phase = .exiting wk := by
        cases phase : t.phase <;> simp [Task.exitWork,phase] at work
        cases work
        rfl
      by_cases sel : s.external.current = some run.tid
      · have probe := exitingProbe sel row ph
        have saved := src.paid last status hit paid pending ⟨s,.schedule run.tid,s,[]⟩ rfl
          (by simp [ChildSink.selected]) probe
        obtain ⟨code,committed⟩ := saved.work t wk row ph
        subst status
        have atRow := rowU.trans row
        have ready : ExitReady {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}}
            run.tid t wk run.sink := by
          cases stage : wk.stage with
          | notify =>
            obtain ⟨c,fu⟩ := facts
            simpa only [ExitReady,stage] using lastThreadOfProcs fu child atRow committed
          | cleanup =>
            obtain ⟨robust,stores⟩ := stop.exitWork _ _ row
            have store := stores wk (by simp [Task.exitWork,ph])
            simpa only [ExitReady,stage] using
              (show wk.childTidStore = none ∧ t.robustHead = 0 ∧
                Syscalls.Exit.mmShared {s.external with tasks := s.external.tasks.insert pid1 p, time := τ} run.tid t = false
                from ⟨store,robust,mmShared_edit inv mi child foundP space row⟩)
          | release =>
            obtain ⟨v,es',enabled⟩ := releaseProbe mi stop sel row ph stage
            have receipt := src.paid last wk.status hit paid pending ⟨s,.reply [],v,es'⟩ rfl
              (by simp [ChildSink.selected,sel]) enabled
            have old := readyOfReplyEdit sel row ph receipt.site
            simp only [ExitReady,stage] at old
            obtain ⟨tab,reader,file,files⟩ := old
            simpa only [ExitReady,stage] using
              (show ∃ tab reader file, ChildReleaseFiles
                (finishExitStage {s.external with tasks := s.external.tasks.insert pid1 p, time := τ} run.tid wk .notify)
                  t tab reader file run.sink
                from ⟨tab,reader,file,releaseFiles_edit child foundP liveP liveP' table files⟩)
        obtain ⟨b,d,a,ev⟩ := e
        change b = _ at atU
        subst atU
        exact pendingAt procs.noNotification atRow ph rfl committed saved.sink ready
      · have probe : ∀ t' w', s.external.task? run.tid = some t' → t'.phase = .exiting w' →
            ∃ v, Engine.step P s (.schedule run.tid) = .next v [] := by
          intro t' w' row' ph'
          cases cur : s.external.current with
          | none => exact ⟨_,VM.engine_schedule_exiting s run.tid t' w' cur procs.noNotification row' ph'⟩
          | some x =>
            have same := current_engine procs child row' off cur
            subst x
            exact (sel cur).elim
        exact awayPaid (u := {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}})
          src probe procs.noNotification rowU rfl rfl sel last status hit paid pending e atU picked accepted

end ProvableZdr.Gate.Proof.Extra.EngineReplay
