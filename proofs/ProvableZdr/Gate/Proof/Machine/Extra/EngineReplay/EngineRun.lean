import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EngineReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Run
import ProvableZdr.Gate.Proof.Sub.GenModel.Facts

/-!
# The engine's own instructions

A run of a live engine that enters a syscall appends the joint edge to the current projection
with the same-input solo run (`advanceLiveRun`). A nontrapping attempt keeps the process table,
so the engine stays live with no fatal status and no deadline cut moves (`engineRunSyscall`).
A completed instruction without a pending event is `CompletedChildRun`; the trapping outcomes
and a completed instruction with a pending event are the named case `EngineRunOther`.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
  Extra.ChildTrack

set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

/-- A processor attempt keeps the process table. -/
theorem attemptProcesses {j u : KernelState} {tid} {i : StepInputs}
    (task : KernelData.UserExecution j.external tid)
    (ran : Attempt.run P j task i = .completed u ∨ Attempt.run P j task i = .syscall u ∨
      ∃ fault, Attempt.run P j task i = .trap fault u) : u.external.processes = j.external.processes := by
  apply Files.attempt_relation (fun k u => u.processes = k.processes) (fun a b => b.trans a) _ _ _ i task ran
  · intro s u stamp f raw
    obtain ⟨_, eq | ⟨_,_,_,_,_,_,eq⟩⟩ := (generatedPlatformFrame s u stamp f raw).changes <;> rw [eq] <;> rfl
  · intro k u tid fault repair
    unfold Attempt.repairWrite? at repair
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repair
    obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repair
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  · intro k u tid trap fails growth
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some growth
    unfold StackGrowth.grow
    split <;> rfl

/-- A nontrapping run keeps the process table. -/
theorem nontrappingProcesses {s u : KernelState} {tid i es}
    {user : KernelData.UserExecution s.external tid} (found : s.external.userExecution? tid = some user)
    (kind : ∃ mid, Attempt.run P s user i = .completed mid ∨ Attempt.run P s user i = .syscall mid)
    (actual : Engine.step P s (.run i) = .next u es) : u.external.processes = s.external.processes := by
  rcases Files.run_relation_or_trapped (fun k u => u.processes = k.processes) (fun _ t h => attemptProcesses t h)
      (fun _ _ eq => eq) actual with keep | ⟨tid',task,_,_,_,current,lookup,ran,_⟩
  · exact keep
  obtain rfl := Option.some.inj (user.selected.symm.trans current)
  cases Option.some.inj (found.symm.trans lookup)
  obtain ⟨_,pass | pass⟩ := kind <;> rw [pass] at ran <;> contradiction

/-- At the actual successor of the matched standalone instruction, the engine accepts
every packet accepted by the joint kernel at the newly saved syscall. -/
def EngineRunEnabled : Prop :=
  ∀ {h j w idx q i finish events run joint b req weights loaded past s mid next}
    {jr : KernelData.UserExecution j.external run.tid},
    Invariant installed h j w → SourceFacts h j → Recorded h idx q run joint →
    Current h idx q run.tid → childExecutable j run.tid = some 4 →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.userExecution? run.tid = some jr → Attempt.run P j jr i = .syscall mid →
    Engine.step P j (.run i) = .next finish events →
    Engine.step P s (.run i) = .next next events →
    RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
    ∀ (_ : KernelData.PendingSyscall finish.external run.tid) ans u es,
      Engine.step P finish (.reply ans) = .next u es → ∃ v ev, Engine.step P next (.reply ans) = .next v ev

/-- A run of a live engine that enters a syscall retains the replay. -/
theorem engineRunSyscallFromSource (frame : SourceImageFrame) (enabled : EngineRunEnabled) {h s w i u es tid mid}
    {jr : KernelData.UserExecution s.external tid}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (current : s.external.current = some tid)
    (child : tid ≠ pid1) (foundE : s.external.userExecution? tid = some jr)
    (engine : childExecutable s tid = some 4) (ran : Attempt.run P s jr i = .syscall mid)
    (step : Engine.step P s (.run i) = .next u es) :
    EngineReplay (h ++ [⟨s,.run i,u,es⟩]) u := by
  have held := src.extra.replay
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have found : s.external.task? tid = some jr.task := TaskAt.lookup jr.toTaskAt
  have userPhase : jr.task.phase = .user := by
    have hu := jr.user
    change jr.task.phase.isUser = true at hu
    cases ph : jr.task.phase <;> first | rfl | simp [ph,Task.Phase.isUser] at hu
  have live : jr.task.exitWork = none := by rw [Task.exitWork,userPhase]
  have awake : ∀ ctx, jr.task.phase ≠ .parked ctx := by intro ctx parked; rw [userPhase] at parked; cases parked
  have alive0 := held.unkilled child found live engine awake
  obtain ⟨i',q,run,joint,b,req,weights,loaded,who,rec,cur,origin,launch⟩ :=
    held.locateCurrent child found live engine alive0
  subst who
  obtain ⟨past,solo,pre,source⟩ := held.walk rec origin launch
  have clear : NoChildNotification ⟨s,.run i,u,es⟩ :=
    ⟨facts.noNotification,(runEdits_notify (KernelFrame.run_edits mi step)).trans facts.noNotification⟩
  have retry := Sub.GenModel.trapRetryUser run.tid i
  obtain ⟨_,silent,_,_,success,_⟩ := advanceRun pre (source cur) foundE clear retry (.inr ⟨mid,ran⟩) step
  have groups : u.external.processes = s.external.processes := nontrappingProcesses foundE ⟨mid,.inr ran⟩ step
  have sameGroup : u.external.process? run.tid.toProcessId = s.external.process? run.tid.toProcessId := by
    unfold KernelData.process?
    rw [groups]
  have aliveU : Unkilled u run.tid := (unkilled_congr sameGroup).mpr alive0
  have liveU : ∀ t', u.external.task? run.tid = some t' → t'.exitWork = none := by
    intro t' row
    cases success with
    | user entry =>
      have ph : t'.phase = .user := by simpa [row] using entry.active
      simp [Task.exitWork,ph]
    | syscall saved before _ _ =>
      have ph : t'.phase = .syscall saved := by simpa [row] using before
      simp [Task.exitWork,ph]
  have noDelivery : Delivery run.tid ⟨s,.run i,u,es⟩ = false :=
    noDeliveryOfAlive (by rw [silent]; rfl) aliveU liveU
  have act : actor s (.run i) = some run.tid := by simp [actor,current]
  have noCall : (Edge.mk s (.run i) u es).call = none := rfl
  have memTid : run.tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have absentAt (x : Tid) (ne : x ≠ pid1) (other : x ≠ run.tid) : s.external.task? x = none := by
    cases row : s.external.task? x with
    | none => rfl
    | some _ =>
      have memX : x ∈ s.external.tasks :=
        Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
      have hx := (facts.domain.task x memX).resolve_left ne
      have ht := (facts.domain.task run.tid memTid).resolve_left child
      exact (other (Option.some.inj (hx.trans ht.symm))).elim
  have image (x : Tid) (ne : x ≠ pid1) : ImageStep ⟨s,.run i,u,es⟩ x :=
    frame inv src ne step (fun c n hc _ _ _ => nomatch hc)
  have onlyU (x : Tid) (t' : Task) (ne : x ≠ pid1) (row : u.external.task? x = some t') : x = run.tid := by
    apply Classical.byContradiction
    intro other
    have gone := (image x ne).absent (absentAt x ne other)
    rw [gone] at row
    cases row
  have keepChild : childAfter (outstandingChild h) ⟨s,.run i,u,es⟩ = outstandingChild h := by
    unfold childAfter; rw [noCall]
  apply retainedRowsStepWith inv held
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c hc _ => nomatch hc)
  · intro x out'
    rw [outstandingChild_snoc,keepChild] at out'
    exact out'
  · intro x t' i'' ne row _ _ active
    exact observe_active' _ _ i'' active (fun c hc _ => nomatch hc)
  · intro x t' ne row _ _ outX
    rw [outstandingChild_snoc,keepChild]
    exact outX
  · intro x ne relevant win
    have same : x = run.tid := by
      rcases relevant with ⟨t',row,_,_⟩ | ⟨i'',q',y,attempt,active,childAt,_,_⟩
      · exact onlyU x t' ne row
      · cases Option.some.inj (active.symm.trans cur.1)
        cases Option.some.inj (attempt.symm.trans rec.attempt)
        exact Option.some.inj (childAt.symm.trans rec.channels.1)
    subst same
    apply ignoredCut win
    · change Option.any _ _ = false
      rw [noCall]
      rfl
    · exact noDelivery
  · intro x
    simp [executed,Id.run] <;> rfl
  · intro x t' ne row liveX engineX
    have same := onlyU x t' ne row
    subst same
    exact ⟨jr.task,found,live,engine,⟨fun _ => alive0,fun _ => aliveU⟩,fun dead => (dead alive0).elim⟩
  · intro x lo picked
    have same := selected_actor act picked
    subst same
    exact cur.2.1
  · intro i'' q' run' joint' b' req' weights' loaded' past' solo' rec' cur' launch' pre' source'
    have sameIdx := Option.some.inj (cur'.1.symm.trans cur.1)
    subst sameIdx
    cases Option.some.inj (rec'.attempt.symm.trans rec.attempt)
    cases Option.some.inj (rec'.projection.symm.trans rec.projection)
    have pick : appendSelected run ⟨s,.run i,u,es⟩ =
        {run with steps := run.steps ++ [⟨s,.run i,u,es⟩]} := by
      simp [appendSelected,ChildSink.selected,current]
    rw [pick]
    obtain ⟨next,walk,after⟩ := advanceLiveRunAt pre' source' foundE clear retry (.inr ⟨mid,ran⟩) step
      (fun matched success' => enabled inv src rec' cur' engine launch' pre' source' foundE ran step matched success')
    exact ⟨_,_,walk,after⟩

/-- The engine's other instructions: the trapping outcomes (repaired faults, fatal and deferred
signals) and a completed instruction that leaves a pending event (`EngineRunOther`; plan:
ProvableZdr.Gate.TraceProofs `RunInputs.traps` and `RunInputs.event`). -/
def EngineRunOther : Prop :=
  ∀ {h s w i u es tid} {jr : KernelData.UserExecution s.external tid},
    Invariant installed h s w → SourceFacts h s →
    s.external.current = some tid → tid ≠ pid1 → s.external.userExecution? tid = some jr →
    ((∃ trap after, Attempt.run P s jr i = .trap trap after) ∨
      ∃ after, Attempt.run P s jr i = .completed after ∧ after.Current_Event ≠ .No_Event) →
    Engine.step P s (.run i) = .next u es → EngineReplay (h ++ [⟨s,.run i,u,es⟩]) u

theorem advanceEngineRunOfFromSource (frame : SourceImageFrame) (enabled : EngineRunEnabled) (other : EngineRunOther) :
    AdvanceEngineRun := by
  intro h s w input u es tid t inv src current child found image _ completed step
  cases foundE : s.external.userExecution? tid with
  | none => simp [Engine.step,current,foundE] at step
  | some jr =>
    have row : s.external.task? tid = some jr.task := TaskAt.lookup jr.toTaskAt
    cases Option.some.inj (found.symm.trans row)
    have userPhase : jr.task.phase = .user := by
      have hu := jr.user
      change jr.task.phase.isUser = true at hu
      cases ph : jr.task.phase <;> first | rfl | simp [ph,Task.Phase.isUser] at hu
    have live : jr.task.exitWork = none := by rw [Task.exitWork,userPhase]
    cases ran : Attempt.run P s jr input with
    | reject => simp [Engine.step,current,foundE,ran] at step
    | gap g => simp [Engine.step,current,foundE,ran] at step
    | completed after =>
      by_cases event : after.Current_Event = .No_Event
      · exact (completed ⟨tid,child,jr,after,foundE,ran,event,Sub.GenModel.trapRetryUser tid input⟩).elim
      · exact other inv src current child foundE (.inr ⟨after,ran,event⟩) step
    | syscall mid => exact engineRunSyscallFromSource frame enabled inv src current child foundE (image live) ran step
    | trap tr after => exact other inv src current child foundE (.inl ⟨tr,after,ran⟩) step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
