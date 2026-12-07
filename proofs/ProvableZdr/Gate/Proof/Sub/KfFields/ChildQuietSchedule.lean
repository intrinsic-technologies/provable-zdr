import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietBase
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchKill

/-! # `GateCalm` across a schedule

A gate row of the target that is active in an undecided group was a row of the source with the
same task, active in an undecided group (`ScheduleRows.Kept.queues`). Its source task has no
pending signal:
- if it was not selected, it was a gate row of the source (a switch keeps every executable), so
  `rowQuiet_of_calm` applies;
- if it was selected, it is the outgoing task of the switch, in phase `.user` (`.starting` and
  `.exec` are excluded at a source, `.exiting` is not active), so G1 (`KfSigkill.gateQuiet`) applies.
Besides PID 1 that row is the only task, so every task of the source is quiet and every group
undecided, and a switch makes no signal pending (`schedule_all_quiet`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Sub.KfChild

private def AllQuiet (k : KernelData) : Prop :=
  ∀ id t, k.task? id = some t → t.signalPending = false

private theorem AllQuiet.set {k : KernelData} (old : AllQuiet k) (tid : Tid) {task : Task}
    (calm : task.signalPending = false) : AllQuiet (k.setTask tid task) := by
  intro q b row
  rw [task?_setTask] at row
  split at row
  · cases row; exact calm
  · exact old _ _ row

set_option maxHeartbeats 1600000 in
/-- Copy of `schedule_all_quiet` (Sub/KfFields/QuietSchedule.lean), private there. -/
private theorem schedule_all_quiet {s u : KernelState} {tid es} (old : AllQuiet s.external)
    (live : ∀ q t, s.external.task? q = some t →
      (s.external.process? t.process).bind Process.groupExit = none)
    (notify : ∀ q t, s.external.task? q = some t → t.rseqNotify = false)
    (step : Engine.step P s (.schedule tid) = .next u es) : AllQuiet u.external := by
  let post : Step.Result → Prop := fun res => match res with
    | .next v _ => AllQuiet v.external
    | _ => True
  change (if _ then Step.Result.reject else Engine.schedule P s tid) = _ at step
  split at step <;> try contradiction
  suffices h : post (Engine.schedule P s tid) by rwa [step] at h
  unfold Engine.schedule
  simp only [Id.run]
  cases target : s.external.taskAt? tid with
  | none => trivial
  | some ref =>
    have row : s.external.task? tid = some ref.task := Option.get_mem ref.present
    have group := live tid _ row
    dsimp only
    have tail (k : KernelData) (kept : AllQuiet k) (ctx : Machine.ThreadContext)
        (intr : Option (BitVec 64 × Syscalls.Errno)) :
        post (Engine.deliverSignals P {ctx.installUser s with
          external := ({k with current := some tid} : KernelData).setTask tid {ref.task with phase := .user}}
          tid [] intr) := by
      let v := {ctx.installUser s with
          external := ({k with current := some tid} : KernelData).setTask tid {ref.task with phase := .user}}
      have seen : v.external.task? tid = some {ref.task with phase := .user} := by
        change (KernelData.setTask _ _ _).task? _ = _
        rw [task?_setTask, ite_eq_left rfl]
      have calm : AllQuiet v.external :=
        AllQuiet.set (k := {k with current := some tid}) kept tid (old tid ref.task row)
      rw [VM.deliverSignals_quiet (s := v) (by simp [seen]; exact old tid ref.task row)
        (by simp [seen]; exact notify tid ref.task row)]
      cases intr with
      | none => exact calm
      | some p => rcases p with ⟨_, _⟩; exact calm
    have parked {q task} (found : s.external.task? q = some task) :
        AllQuiet (s.external.setTask q
          {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
      old.set q (old q task found)
    let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
        (intr : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
      let k := {k with current := some tid}
      if ref.task.exitWork.isSome then return .next {s with external := k} []
      if let some status := (s.external.process? ref.task.process).bind Process.groupExit then
        match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
        | .next next events =>
          if (next.external.task? tid).any (·.exitWork.isSome) then
            return .next {next with external.current := some tid} events
          return .next next events
        | result => return result
      match incoming with
      | none => return .next {s with external := k} []
      | some ctx => return Engine.deliverSignals P {ctx.installUser s with
          external := k.setTask tid {ref.task with phase := .user}} tid [] intr
    have finishQuiet (k : KernelData) (kept : AllQuiet k) (i j) : post (finish k i j) := by
      unfold finish
      simp only [Id.run, group]
      split
      · exact kept
      · cases i with
        | none => exact kept
        | some ctx => exact tail k kept ctx j
    let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
        Step.Result := Id.run do
      let mut k := s.external
      if let some current := k.current then
        let some task := k.task? current | return .reject
        match task.phase with
        | .user =>
          let ctx := Machine.ThreadContext.capture s
          if ctx.inShadow then return .reject
          if Machine.debugPending s then return .gap (.feature "a pending debug trap")
          if s.CPL != 3 then return .reject
          k := k.setTask current {Rseq.scheduleRefresh task with phase := .parked ctx}
        | .starting _ _ | .exiting _ | .exec => pure ()
        | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
      return finish k i j
    have out (i j) : post (outgoing i j) := by
      unfold outgoing
      simp only [Id.run]
      repeat' first | exact finishQuiet _ old _ _ | exact finishQuiet _ (parked (by assumption)) _ _ | trivial | split
    by_cases cur : (s.external.current == some tid) = true
    · rw [ite_eq_left cur]
      cases ref.task.phase <;> first | exact old | trivial
    rw [ite_eq_right cur]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind Process.groupExit).isNone && !s.external.onlyThread tid ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    rw [ite_eq_right busy]
    cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
      | trivial
      | exact out none none
      | (rename_i ctx; exact out (some ctx) none)
      | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
      | (rw [group]; exact True.intro)

/-- `GateCalm` across a schedule. -/
theorem gateCalm_schedule {h s w u es t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : GateCalm s) (step : Engine.step P s (.schedule t) = .next u es) : GateCalm u := by
  have mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  by_cases selected : s.external.current = some t
  · obtain ⟨rfl, rfl⟩ := Procs.schedule_current_identity selected step
    exact old
  intro id gate
  obtain ⟨child, engine, _⟩ := gate
  apply RowQuiet.calm
  intro task proc row group active undecided
  have frame := KernelFrame.schedule mi step
  obtain ⟨b, was, keeps⟩ := frame.tasks.tasks id task row
  have image := childExecutable_of_task (s := s) (u := u) frame.tasks.exe row was keeps.1
  have same := frame.rows.tasks id
  rw [row, was, Option.map_some, Option.map_some] at same
  have process : task.process = b.process := congrArg Prod.fst (Option.some.inj same)
  obtain ⟨prev, hit, qrel⟩ := frame.rows.queues.tasks id task row
  cases Option.some.inj (was.symm.trans hit)
  have idle := (qrel active).1
  obtain ⟨g, had, grel⟩ := frame.rows.queues.groups task.process proc group
  have live := (grel undecided).1
  rw [process] at had
  have calm : b.signalPending = false := by
    by_cases cur : s.external.current = some id
    · have quiet := KfSigkill.gateQuiet KfSigkill.pid1ResumeOthers inv src
      obtain ⟨target, found⟩ : ∃ x, s.external.task? t = some x := by
        cases r : s.external.task? t with
        | some x => exact ⟨x, rfl⟩
        | none =>
          exfalso
          have scheduled : Engine.schedule P s t = .next u es := by
            simpa only [Engine.step, facts.noNotification, Option.isSome_none, Bool.and_false,
              Bool.false_eq_true, ite_false] using step
          unfold Engine.schedule at scheduled
          cases ht : s.external.taskAt? t with
          | none => simp [Id.run, ht] at scheduled
          | some ref =>
            have present : s.external.task? t = some ref.task := Option.get_mem ref.present
            rw [r] at present
            cases present
      have phases := (Extra.EngineReplay.schedule_away found selected facts.noNotification step).2
        id b cur was
      rcases phases with ph | ⟨c, a, ph⟩ | ⟨wk, ph⟩ | ph
      · exact quiet id b cur child was (Or.inl ph)
      · exact (src.extra.prefixRest.noStarting _ _ c a was ph).elim
      · simp [Task.exitWork, ph] at idle
      · exact (facts.noExec_of_empty mi.childCalls.gate.noExec was ph).elim
    · exact rowQuiet_of_calm mi (old id ⟨child, fun e => engine (image.trans e), cur⟩) b g was had
        idle live
  have which {q x} (found : s.external.task? q = some x) : q = pid1 ∨ q = id := by
    have member {j y} (look : s.external.task? j = some y) :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some look)
    rcases facts.domain.task q (member found) with init | other
    · exact .inl init
    · exact .inr (Option.some.inj (other.trans ((facts.domain.task id (member was)).resolve_left child).symm))
  apply schedule_all_quiet (s := s) (tid := t) _ _ (fun _ _ hit => mi.childCalls.refresh facts.tasks hit) step id task row
  · intro q x found
    rcases which found with init | other
    · subst q; exact mi.pid1.pid1Quiet.not_pending found
    · subst q; exact Option.some.inj (was.symm.trans found) ▸ calm
  · intro q x found
    rcases which found with init | other
    · subst q
      obtain ⟨p, hp, init, _⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (hp.symm.trans found)
      obtain ⟨g, hg, noExit, _⟩ := mi.pid1.pid1Process.group
      simp [init, hg, noExit]
    · subst q
      rw [← Option.some.inj (was.symm.trans found), had, Option.bind_some, live]

end ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
