import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs Census

private theorem idle_switch {s u : KernelState} {tid es} (mi : MachineInv s) (idle : s.external.current = none)
    (peer : tid ≠ pid1) (ref : KernelData.TaskAt s.external tid) (got : s.external.taskAt? tid = some ref)
    (step : Engine.schedule P s tid = .next u es) :
    (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
  obtain ⟨_,facts⟩ := mi.procs
  have other : ref.task.process ≠ .namespaceInit := by
    rw [facts.leaders _ _ (TaskAt.lookup ref)]
    exact fun h => peer (congrArg ProcessId.leaderTid h)
  let k := {s.external with current := some tid}
  let finish (incoming : Option Machine.ThreadContext) (intr : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
    if ref.task.exitWork.isSome then return .next {s with external := k} []
    if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
      match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status with
      | .next next events =>
        if (next.external.task? tid).any (·.exitWork.isSome) then
          return .next {next with external.current := some tid} events
        return .next next events
      | result => return result
    match incoming with
    | none => return .next {s with external := k} []
    | some ctx =>
      return Engine.deliverSignals P {ctx.installUser s with
        external := k.setTask tid {ref.task with phase := .user}} tid [] intr
  have finishPhase (i j) (ran : finish i j = .next u es) :
      (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
    dsimp only [finish,Id.run] at ran
    split at ran
    · cases ran; rfl
    · cases grp : (s.external.process? ref.task.process).bind (·.groupExit) with
      | some status =>
        simp only [grp] at ran
        cases killed : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k}
            ref.task.process status with
        | next next events =>
          have kept := phaseExact_fatal_delivery (s := {s with external := k}) mi.pid1.pid1Process.rootNamespace
            ((Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions).init |> Option.map_eq_some_iff.mp)
            other killed
          simp only [killed] at ran
          split at ran <;> cases ran <;> exact kept.1
        | _ => simp [killed] at ran
      | none =>
        simp only [grp] at ran
        cases i with
        | none => cases ran; rfl
        | some ctx =>
          let v := k.setTask tid {ref.task with phase := .user}
          have set := phaseExact_setTask_other k tid {ref.task with phase := .user} peer
          have safe := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
          have ok : Files.DeliveryReady v := ⟨safe.root,set.2.1.trans safe.init,safe.actions⟩
          have proc : ∀ t, v.task? tid = some t → t.process ≠ .namespaceInit := by
            intro t row
            simp only [v,task?_setTask,ite_true,Option.some.injEq] at row
            subst t; exact other
          exact (phaseExact_deliverSignals ok peer proc ran).1.trans set.1
  unfold Engine.schedule at step
  have away : (s.external.current == some tid) = false := by simp [idle]
  simp only [got,Id.run,away,Bool.false_eq_true,ite_false] at step
  by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread tid ref.task.process) = true
  · rw [ite_eq_left busy] at step; contradiction
  · rw [ite_eq_right busy] at step
    cases ph : ref.task.phase with
    | parked ctx =>
      simp only [ph,pure_bind,idle] at step
      exact finishPhase (some ctx) none step
    | interrupted e c =>
      simp only [ph,pure_bind,idle] at step
      exact finishPhase (some (e.complete c.result)) (some (e.context.get .rax,c)) step
    | starting _ _ | exiting _ | exec =>
      simp only [ph,pure_bind,idle] at step
      exact finishPhase none none step
    | blocked e w =>
      simp only [ph] at step
      by_cases dead : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true
      · rw [ite_eq_left dead] at step
        simp only [pure_bind,idle] at step
        exact finishPhase none none step
      · rw [ite_eq_right dead] at step; contradiction
    | user | syscall _ | trapped _ => simp only [ph] at step; contradiction

/-- A scheduler cannot retire a saved parent entry. A selected pending call holds the
processor; a blocked parent has a live thread group and cannot be scheduled for exit. -/
theorem schedule_saved_phase {s u : KernelState} {tid es t entry} (mi : MachineInv s)
    (found : s.external.task? pid1 = some t) (saved : entryOf t.phase = some entry)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
  obtain ⟨_,facts⟩ := mi.procs
  have sched : Engine.schedule P s tid = .next u es := by
    simpa only [Engine.step,facts.noNotification,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false] using step
  obtain ⟨ref,got⟩ : ∃ ref, s.external.taskAt? tid = some ref := by
    cases got : s.external.taskAt? tid with
    | some ref => exact ⟨ref,rfl⟩
    | none => simp [Engine.schedule,got] at sched
  by_cases same : s.external.current = some tid
  · simp only [Engine.schedule,Id.run,got,same,beq_self_eq_true,ite_true] at sched
    cases ph : ref.task.phase <;> simp only [ph] at sched <;> first | contradiction | cases sched; rfl
  have kinds : t.phase = .syscall entry ∨ ∃ w, t.phase = .blocked entry w := by
    have good := (mi.pid1.settled _ found).phase
    cases ph : t.phase <;> simp_all [entryOf,GoodPhase]
  by_cases parent : tid = pid1
  · subst tid
    have eq := Option.some.inj ((TaskAt.lookup ref).symm.trans found)
    obtain ⟨p,row,alive,_,_⟩ := mi.pid1.pid1Process.group
    have init := facts.leaders _ _ found
    have group : t.process = .namespaceInit := init
    have dead : (s.external.process? t.process).bind (·.groupExit) = none := by rw [group,row]; exact alive
    rcases kinds with ph | ⟨w,ph⟩ <;> simp [Engine.schedule,Id.run,got,eq,ph,dead,same] at sched
  · cases cur : s.external.current with
    | none => exact idle_switch mi cur parent ref got sched
    | some id =>
      by_cases init : id = pid1
      · subst id
        rcases kinds with ph | ⟨w,ph⟩
        · rw [VM.engine_schedule_other_pending cur found ph parent] at step; contradiction
        · exact (Procs.blocked_off_current facts.tasks found ph cur).elim
      · have occupied : id ∈ s.external.tasks := Std.TreeMap.contains_iff_mem.mp (by
          have ok := facts.tasks
          simp only [KernelData.tasksValid,Bool.and_eq_true] at ok
          have present := ok.1.1.1.1
          change s.external.current.all s.external.tasks.contains = true at present
          simpa only [cur,Option.all_some] using present)
        have target : tid ∈ s.external.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr ref.present
        have a := (facts.domain.task id occupied).resolve_left init
        have b := (facts.domain.task tid target).resolve_left parent
        exact (same (cur.trans (a.trans b.symm))).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop
