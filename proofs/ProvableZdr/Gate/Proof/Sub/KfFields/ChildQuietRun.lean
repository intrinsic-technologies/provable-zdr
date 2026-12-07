import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietBase
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietResume
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive

/-! # `GateCalm` across a run, and across the environment decisions

A run either keeps every signal view, every executable and, at a source, the selection (an attempt,
then possibly the caller's syscall entry), or a trap commits the group exit of the trapping task.
In the first case a gate row of the target was a gate row of the source with the same signal view
(`CalmRow.setter`). In the second, every child row is in the trapping task's group, now exiting,
so `CalmRow` holds vacuously (as in `ChildCases.childQuiet_step_run`).

A network event keeps the task table, the selection and every surviving group's row; a trigger
and an external reap are rejected at a source. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Sub.KfChild

/-- What an attempt and a syscall entry keep. -/
private def RunKeeps (k v : KernelData) : Prop :=
  (∀ child, Procs.Facts k child → v.current = k.current) ∧ SetterFrame k v ∧
    (∀ id, (v.space? id).bind (·.executable) = (k.space? id).bind (·.executable)) ∧
    ∀ q t, v.task? q = some t → ∃ b, k.task? q = some b ∧ t.space = b.space

/-- `GateCalm` across a run. -/
theorem gateCalm_run {h s w u es inputs} (_inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : GateCalm s) (step : Engine.step P s (.run inputs) = .next u es) : GateCalm u := by
  have mi := src.machine
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  obtain ⟨_, facts⟩ := mi.procs
  obtain normal | ⟨tid, owner, mid, trap, ref, _, _, ran, _, _, edge⟩ :=
    Files.run_relation_or_trapped RunKeeps
      (fun i owner ran => by
        have kept := ChildKept.attempt platform i owner ran
        refine ⟨fun child old => (old.attempt platform i owner ran).2,
          ⟨fun q => (attempt_signalFrame platform.signalFrame q i owner ran).symm,
           fun q => by simp only [KernelData.process?, (Files.attempt_processes platform i owner ran).2.1]⟩,
          kept.exe, fun q t row => ?_⟩
        obtain ⟨b, before, props⟩ := kept.tasks q t row
        exact ⟨b, before, props.1⟩)
      (fun {k v tid} caller e prior => by
        have found : v.task? tid = some caller.task := Option.get_mem caller.present
        have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
        refine ⟨fun child old => prior.1 child old,
          prior.2.1.trans (KfSigkill.setter_setTask (.refl v) found (by simp [taskSignalView, Task.exitWork, ph])),
          fun id => prior.2.2.1 id, fun q t row => ?_⟩
        rw [task?_setTask] at row
        split at row
        · rename_i same
          subst same
          cases row
          exact prior.2.2.2 tid caller.task found
        · exact prior.2.2.2 q t row) step
  · intro id gate
    obtain ⟨child, engine, other⟩ := gate
    cases row : u.external.task? id with
    | none => intro t p found; rw [row] at found; cases found
    | some t =>
      obtain ⟨b, before, space⟩ := normal.2.2.2 id t row
      have image := childExecutable_of_task (s := s) (u := u) normal.2.2.1 row before space
      have cur : u.external.current = s.external.current := normal.1 _ facts
      exact (old id ⟨child, fun e => engine (image.trans e), fun e => other (cur.trans e)⟩).setter
        normal.2.1
  · obtain ⟨proc, sig, present, other, rfl⟩ := accepted_trap_groupExit mi owner ran ref edge
    have midFacts := (facts.attempt platform inputs owner (.inr (.inr ⟨trap, ran⟩))).1
    have lead := midFacts.leaders tid ref.task (Option.get_mem ref.present)
    have domain := Procs.domain_of_child_group midFacts (id := tid)
      (fun eq => other (lead.trans (congrArg Tid.toProcessId eq))) (lead ▸ present)
    let status := ExitStatus.killed sig true
    let members := mid.external.threadsInOrder ref.task.process
    have rows := ScheduleRows.group_exit mid.external ref.task.process proc status members
    intro q gate t p row group _ live _
    have child := gate.1
    have taskEq := rows.tasks q
    rw [row, Option.map_some] at taskEq
    obtain ⟨b, before, eq⟩ := Option.map_eq_some_iff.mp taskEq.symm
    have identity : t.process = q.toProcessId :=
      (congrArg Prod.fst eq).symm.trans (midFacts.leaders q b before)
    have same := (domain.task q
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some before))).resolve_left child
    cases Option.some.inj same
    have committed := startGroupExit_commits mid.external present status members
    rw [← lead] at identity
    let final := VM.startGroupExitMembers mid.external ref.task.process proc status members
    change final.process? t.process = some p at group
    change (final.process? ref.task.process).bind Process.groupExit = _ at committed
    have foundGroup : final.process? ref.task.process = some p := identity ▸ group
    rw [foundGroup, Option.bind_some, live] at committed
    contradiction

/-- `GateCalm` across a network event: it keeps the task table, the selection and the address
spaces, and every group of the target is a group of the source. -/
theorem gateCalm_network {h s w u es id ev} (_inv : Invariant installed h s w) (_src : SourceFacts h s)
    (old : GateCalm s) (step : Engine.step P s (.network id ev) = .next u es) : GateCalm u := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  have tasks : u.external.tasks = s.external.tasks := by
    have h := congrArg (fun z : KernelState => z.external.tasks) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have spaces : u.external.spaces = s.external.spaces := by
    have h := congrArg (fun z : KernelState => z.external.spaces) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have cur : u.external.current = s.external.current := by
    have h := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have env : (∃ i e, Decision.network id ev = .network i e) ∨
      (∃ file a, Decision.network id ev = .trigger file a) ∨
      (∃ pid, Decision.network id ev = .reapExternal pid) := .inl ⟨id, ev, rfl⟩
  intro q gate
  obtain ⟨child, engine, other⟩ := gate
  have image : childExecutable u q = childExecutable s q := by
    simp only [childExecutable, KernelData.task?, KernelData.space?, tasks, spaces]
  exact (old q ⟨child, fun e => engine (image.trans e), fun e => other (cur.trans e)⟩).of_views
    (environment_task_signalView step env q)
    (fun pid p got => ⟨p, environment_process_retained step env got, rfl⟩)

/-- A trigger is rejected at a source (no timer is armed). -/
theorem gateCalm_trigger {h s w u es file answers} (_inv : Invariant installed h s w)
    (src : SourceFacts h s) (_old : GateCalm s)
    (step : Engine.step P s (.trigger file answers) = .next u es) : GateCalm u := by
  rw [VM.engine_trigger_unarmed file answers src.machine.timers.unarmed] at step
  contradiction

/-- An external reap is rejected at a source (every other group is PID 1's child). -/
theorem gateCalm_reapExternal {h s w u es pid} (_inv : Invariant installed h s w)
    (src : SourceFacts h s) (_old : GateCalm s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) : GateCalm u := by
  obtain ⟨_, facts⟩ := src.machine.procs
  rw [reapExternal_rejected facts.parents src.machine.pid1.pid1Process] at step
  contradiction

end ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
