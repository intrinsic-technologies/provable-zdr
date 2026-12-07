import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Advance

/-!
# Schedules that are not a live reselection

`AdvanceSchedule` (in `Advance.lean`) is split by whether the schedule selects the current task.

- `scheduleStutter`: reselecting the current task that is not live (not PID 1, not just selected,
  not in user mode or at a saved syscall). The step changes nothing. For the engine's own row, the
  task is in exit work (`exec` is never reached and `starting` is excluded by `EngineStarted`), and
  the sink at the last selected edge is still the joint sink (`ExitingSink`).
- `ScheduleSwitch`: a schedule of another task (named).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- The engine of a current replay row is never in the `starting` phase: it started before its
exec (`EngineStarted`). -/
def EngineStarted : Prop :=
  ∀ {h j w i q run joint t}, Invariant installed h j w → SourceFacts h j → Recorded h i q run joint →
    Current h i q run.tid → j.external.task? run.tid = some t → ∀ c a, t.phase ≠ .starting c a

/-- No task of a held state is in the `starting` phase (`PrefixRest.noStarting`). -/
theorem engineStarted : EngineStarted :=
  fun _ src _ _ row c a => src.extra.prefixRest.noStarting _ _ c a row

/-- While the engine of a current replay row is in exit work and a schedule of it is accepted,
no turn since its last selected edge has changed the sink, whether or not the engine is selected:
PID 1 drains the engine's output only after its last selected edge
(`GateContract.preservesChildSink`, with the schedule as the later selected edge) (`ExitingSink`).
-/
def ExitingSink : Prop :=
  ∀ {h j w i q run joint t work u es}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid →
    j.external.task? run.tid = some t → t.phase = .exiting work →
    Engine.step P j (.schedule run.tid) = .next u es →
    sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps = Llama2c.pipeBytes j run.sink

/-- A schedule of a task other than the current one (`ScheduleSwitch`). -/
def ScheduleSwitch : Prop :=
  ∀ {h s w tid u es}, Invariant installed h s w → SourceFacts h s → s.external.current ≠ some tid →
    Engine.step P s (.schedule tid) = .next u es → EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u

/-- An accepted reselection of the current task finds it in user mode, at a saved syscall, starting,
in exit work or in exec. -/
theorem currentPhase {j u es tid t} (current : j.external.current = some tid)
    (row : j.external.task? tid = some t) (step : Engine.step P j (.schedule tid) = .next u es) :
    t.phase = .user ∨ (∃ entry, t.phase = .syscall entry) ∨ (∃ c a, t.phase = .starting c a) ∨
      (∃ work, t.phase = .exiting work) ∨ t.phase = .exec := by
  obtain ⟨ref, atTarget, same⟩ := taskAt?_of_task? row
  have scheduled : Engine.schedule P j tid = .next u es := by
    simpa only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] using step
  unfold Engine.schedule at scheduled
  simp only [Id.run, atTarget, same, current, beq_self_eq_true, ite_true] at scheduled
  cases ph : t.phase <;> simp only [ph] at scheduled <;> (try simp at scheduled) <;> simp

/-- Reselecting the current task when it is not live. -/
theorem scheduleStutter (started : EngineStarted) (exitingSink : ExitingSink)
    {h j w u es tid} (inv : Invariant installed h j w) (src : SourceFacts h j)
    (current : j.external.current = some tid) (change : ¬ LiveSchedule h j tid)
    (step : Engine.step P j (.schedule tid) = .next u es) :
    EngineReplay (h ++ [⟨j,.schedule tid,u,es⟩]) u := by
  have mi := src.machine
  have held := src.extra.replay
  obtain ⟨t,row⟩ : ∃ t, j.external.task? tid = some t := by
    cases row : j.external.task? tid with
    | some t => exact ⟨t,rfl⟩
    | none => rw [VM.engine_schedule_absent row] at step; contradiction
  have phases := currentPhase current row step
  obtain ⟨same,quiet⟩ := schedule_current current step
  subst u es
  let e := currentSchedule j tid
  have empty : e.events = [] := rfl
  have mon := monitorAtSilent (h := h) (e := e) rfl empty rfl
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply retainedStep (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · exact fun other win => ignoredCut win (by rfl) (noDeliveryOfRows empty rfl rfl)
  · exact fun _ => rfl
  · exact fun _ t _ row work image => ⟨t,row,work,image,Iff.rfl,fun ctx phase => ⟨ctx,phase⟩⟩
  · intro other lo picked
    have who : tid = other := beq_iff_eq.mp picked
    subst other
    have child : tid ≠ pid1 := by rintro rfl; contradiction
    exact ((inv.endpoint.refined.lifetime.domain.task tid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).resolve_left child).symm
  · intro i q run joint b req weights loaded past solo rec cur _ p source
    by_cases same : tid = run.tid
    · subst tid
      obtain ⟨_,procs⟩ := mi.procs
      refine ⟨past,solo,?_⟩
      have result : let updated := {run with steps := run.steps ++ [e]}
          ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past j solo := by
        by_cases latest : LastSelected h j run.tid
        · have windows := Launch.strictWindowInv_monAt installed h
            (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
          have open_ := (windows.win.open_iff _ _ rec.attempt).mpr cur.1
          exact advanceCurrentObservedSchedule p source (rec.lastOutput open_ cur latest) current
            procs.noNotification step
        · have notLive : ¬ (t.phase = .user ∨ ∃ entry, t.phase = .syscall entry) :=
            fun ph => change ⟨current,.inr (.inr ⟨t,row,ph⟩)⟩
          rcases phases with user | saved | ⟨c,a,starting⟩ | ⟨work,exiting⟩ | exec
          · exact (notLive (.inl user)).elim
          · exact (notLive (.inr saved)).elim
          · exact (started inv src rec cur row c a starting).elim
          · exact advanceCurrentObservedSchedule p source (exitingSink inv src rec cur row exiting step)
              current procs.noNotification step
          · exact (KernelFrame.noExecPhase mi row exec).elim
      simpa only [appendSelected,List.filter_cons,List.filter_nil,ChildSink.selected,e,beq_self_eq_true,
        ite_true] using result
    · have skip : ChildSink.selected run.tid e = false := by simp [ChildSink.selected,e,same]
      simpa [appendSelected,skip] using (show ∃ past' next, ProjectionPrefix run joint loaded run.steps past' next ∧
        NextSource run past' j next from ⟨past,solo,p,source⟩)

/-- The non-live schedules, split by whether they reselect the current task. -/
theorem advanceSchedule (started : EngineStarted) (exitingSink : ExitingSink) (switch : ScheduleSwitch) :
    AdvanceSchedule := by
  intro h s w tid u es inv src change step
  by_cases current : s.external.current = some tid
  · exact scheduleStutter started exitingSink inv src current change step
  · exact switch inv src current step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
