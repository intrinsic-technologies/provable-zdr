import ProvableZdr.Gate.Contracts.Coverage.KernelFrame
import ProvableZdr.Gate.Contracts.Coverage.KernelWalk

/-! # The scheduling decision, for PID 1's user context

`ctxFrame_schedule`: every accepted `.schedule` is a `CtxFrame`. A switch away from running PID 1
parks its live registers; a switch to a parked PID 1 installs the parked context, and with no
pending signal its delivery pass leaves the processor alone; a group exit it queues and the signals
it delivers to another task keep PID 1's saved context (`Kept`). -/

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The task clause of `CtxFrame`, up to an intermediate kernel. -/
private def TaskClause (s : KernelState) (k : KernelData) : Prop :=
  ∀ new, k.task? pid1 = some new → ∃ old, s.external.task? pid1 = some old ∧
    (PhaseKept old.phase new.phase ∨
      (Control.selected s ∧ new.phase = .parked (Machine.ThreadContext.capture s)))

private theorem TaskClause.kept {s : KernelState} {k u : KernelData} (prior : TaskClause s k)
    (kept : Pid1Kept k u) : TaskClause s u := by
  intro new found
  obtain ⟨mid, was, late⟩ := kept new found
  obtain ⟨old, origin, early | ⟨selected, parked⟩⟩ := prior mid was
  · exact ⟨old, origin, .inl (early.trans late)⟩
  · refine ⟨old, origin, ?_⟩
    rw [parked] at late
    cases phase : new.phase with
    | parked ctx =>
      rw [phase] at late
      rcases late with same | ⟨entry, v, carries, _⟩
      · exact .inr ⟨selected, same.symm⟩
      · rcases carries with bad | ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
    | syscall entry =>
      rw [phase] at late
      rcases late with bad | ⟨_, bad⟩ <;> cases bad
    | blocked entry wait =>
      rw [phase] at late
      rcases late with ⟨_, bad⟩ | ⟨bad, _⟩ <;> cases bad
    | interrupted entry code =>
      rw [phase] at late
      cases late
    | starting context address =>
      rw [phase] at late
      cases late
    | exec =>
      rw [phase] at late
      cases late
    | user | trapped _ | exiting _ => exact .inl trivial

/-- An intermediate kernel of a switch: the task clause, and what default delivery reads. -/
private structure Switch (s : KernelState) (k : KernelData) : Prop where
  task : TaskClause s k
  host : k.hostFacts = s.external.hostFacts
  groups : k.processes = s.external.processes
  thread : ∀ tid, (k.task? tid).map Task.process = (s.external.task? tid).map Task.process

private theorem Switch.initial (s : KernelState) : Switch s s.external :=
  ⟨fun new found => ⟨new, found, .inl (.refl _)⟩, rfl, rfl, fun _ => rfl⟩

private theorem Switch.current {s : KernelState} {k : KernelData} (prior : Switch s k)
    (current : Option Tid) : Switch s {k with current} :=
  ⟨prior.task, prior.host, prior.groups, prior.thread⟩

private theorem Switch.set {s : KernelState} {k : KernelData} (prior : Switch s k) (tid : Tid)
    (task : Task) (same : (s.external.task? tid).map Task.process = some task.process)
    (clause : tid = pid1 → ∃ old, s.external.task? pid1 = some old ∧
      (PhaseKept old.phase task.phase ∨
        (Control.selected s ∧ task.phase = .parked (Machine.ThreadContext.capture s)))) :
    Switch s (k.setTask tid task) := by
  refine ⟨?_, prior.host, prior.groups, ?_⟩
  · intro new found
    rw [task?_setTask] at found
    split at found
    · rename_i eq
      cases Option.some.inj found
      exact clause eq
    · exact prior.task new found
  · intro other
    rw [task?_setTask]
    split
    · subst other; exact same.symm
    · exact prior.thread _

private theorem Switch.ready {s : KernelState} {k : KernelData} (prior : Switch s k)
    (old : Files.DeliveryReady s.external) : Files.DeliveryReady k := by
  refine ⟨prior.host ▸ old.root, (prior.thread _).trans old.init, ?_⟩
  intro id p got
  exact old.actions _ _ (by simpa only [KernelData.process?, prior.groups] using got)

private def schedPost (s : KernelState) : Step.Result → Prop
  | .next u _ => CtxFrame s u
  | _ => True

/-- With no pending signal and no interrupted call, the delivery pass leaves the processor alone. -/
private theorem quiet_delivery_cpu {p : Machine.Platform} {s u : KernelState} {t es out}
    (calm : ∀ task, s.external.task? t = some task → task.signalPending = false)
    (ran : Engine.deliverSignals p s t es none = .next u out) :
    u.RIP = s.RIP ∧ u.RFLAGS = s.RFLAGS := by
  have finished : Rseq.onUserReturn t (.next s es) = .next u out := by
    cases found : s.external.task? t with
    | none =>
      simp only [Engine.deliverSignals, found] at ran
      exact ran
    | some task =>
      simp only [Engine.deliverSignals, found, calm task found, Bool.false_eq_true, ite_false] at ran
      exact ran
  simp only [Rseq.onUserReturn] at finished
  split at finished
  · rename_i why _
    cases why <;> contradiction
  · cases finished
    exact ⟨rfl, rfl⟩

private theorem deliver {s v : KernelState} {p t es intr} (h : Switch s v.external)
    (old : Files.DeliveryReady s.external) (cur : v.external.current = some t)
    (live : t = pid1 → intr = none ∧
      (∀ task, v.external.task? pid1 = some task → task.signalPending = false) ∧
      ∃ ctx, Source s ctx ∧ v.RIP = ctx.RIP ∧ v.RFLAGS = ctx.RFLAGS) :
    schedPost s (Engine.deliverSignals p v t es intr) := by
  cases run : Engine.deliverSignals p v t es intr with
  | next u out =>
    have kept := Kept.default_delivery (h.ready old) run
    refine ⟨h.task.kept kept.saved, ?_⟩
    intro selected
    have target : t = pid1 := Option.some.inj (cur.symm.trans (kept.selected selected.1))
    subst target
    obtain ⟨rfl, calm, ctx, source, rip, flags⟩ := live rfl
    obtain ⟨sameRip, sameFlags⟩ := quiet_delivery_cpu calm run
    exact ⟨ctx, source, sameRip.trans rip, by rw [sameFlags, flags]⟩
  | _ => trivial

private theorem kill {s v : KernelState} {tid pid status} (h : Switch s v.external)
    (old : Files.DeliveryReady s.external) (cur : v.external.current = some tid)
    (clean : tid ≠ pid1) : schedPost s (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) v pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) v pid status with
  | next u es =>
    have ready := h.ready old
    have kept := Kept.fatal_delivery ready.root (Option.map_eq_some_iff.mp ready.init) ran
    dsimp only
    split
    · exact ⟨h.task.kept kept.saved, fun selected => (clean (Option.some.inj selected.1)).elim⟩
    · exact ⟨h.task.kept kept.saved, fun selected =>
        (clean (Option.some.inj (cur.symm.trans (kept.selected selected.1)))).elim⟩
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} (p : Machine.Platform) (t : Tid)
    (ready : Files.DeliveryReady s.external) (quiet : Cleanup.Pid1SignalsQuiet s.external)
    (facts : Pid1ProcessFacts s.external)
    (calm : ∀ task entry code, s.external.task? pid1 = some task →
      task.phase ≠ .interrupted entry code) :
    schedPost s (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have lookup : s.external.task? t = some ref.task := Option.get_mem ref.present
    have target : (s.external.task? t).map Task.process = some ref.task.process := by
      rw [lookup]; rfl
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact CtxFrame.of_same rfl rfl rfl | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals p {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (kept : Switch s k) (same : k.task? t = some ref.task) (i j)
          (src : ∀ c, i = some c → t = pid1 → Source s c ∧ j = none)
          (noUser : i = none → ref.task.phase.isUser = false) : schedPost s (finish k i j) := by
        have selected := kept.current (some t)
        unfold finish
        simp only [Id.run]
        split
        · rename_i exiting
          refine ⟨selected.task, ?_⟩
          intro chosen
          have isInit : t = pid1 := Option.some.inj chosen.1
          subst isInit
          obtain ⟨t0, found0, _, noExit, _⟩ := facts.task
          cases Option.some.inj (lookup.symm.trans found0)
          simp [noExit] at exiting
        · split
          · rename_i status exits
            apply kill (v := {s with external := {k with current := some t}}) selected ready rfl
            rintro rfl
            obtain ⟨t0, found0, proc, _, _⟩ := facts.task
            cases Option.some.inj (lookup.symm.trans found0)
            obtain ⟨g, gfound, alive, _, _⟩ := facts.group
            rw [proc, gfound] at exits
            simp [alive] at exits
          · cases i with
            | none =>
              refine ⟨selected.task, ?_⟩
              intro chosen
              have isInit : t = pid1 := Option.some.inj chosen.1
              subst isInit
              have user := chosen.2
              rw [show ({s with external := {k with current := some pid1}} : KernelState).external.task? pid1 =
                some ref.task from same] at user
              simp [noUser rfl] at user
            | some c =>
              apply deliver (v := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) _ ready rfl
              · rintro rfl
                obtain ⟨source, quietCall⟩ := src c rfl rfl
                refine ⟨quietCall, ?_, c, source, rfl, rfl⟩
                intro task found
                rw [task?_setTask, if_pos rfl] at found
                have base := quiet.not_pending lookup
                rw [← Option.some.inj found]
                exact base
              · exact selected.set t _ target (by rintro rfl; exact ⟨ref.task, lookup, .inl trivial⟩)
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) (src : ∀ c, i = some c → t = pid1 → Source s c ∧ j = none)
          (noUser : i = none → ref.task.phase.isUser = false) :
          schedPost s (outgoing i j) := by
        have parked {tid task} (chosen : s.external.current = some tid)
            (found : s.external.task? tid = some task) (user : task.phase = .user) :
            Switch s (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) ∧
            (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}).task? t = some ref.task := by
          have other : ¬ tid = t := by
            rintro rfl
            exact current (by simp [chosen])
          refine ⟨(Switch.initial s).set tid _ (by rw [found]; rfl) ?_, ?_⟩
          · rintro rfl
            exact ⟨task, found, .inr ⟨⟨chosen, by rw [found]; simp [user, Task.Phase.isUser]⟩, rfl⟩⟩
          · rw [task?_setTask]
            split
            · rename_i eq
              exact (other eq).elim
            · exact lookup
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ (.initial _) lookup _ _ src noUser
          | exact tail _ (parked (by assumption) (by assumption) (by assumption)).1
              (parked (by assumption) (by assumption) (by assumption)).2 _ _ src noUser
          | trivial
          | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none (fun c eq => by cases eq) (fun _ => by rw [ph]; rfl)
        | (rename_i ctx
           exact out (some ctx) none
             (fun c eq isInit => by
               cases eq; subst isInit
               exact ⟨.inr (.inl ⟨ref.task, lookup, ph⟩), rfl⟩)
             (fun eq => by cases eq))
        | (rename_i entry code
           exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code))
             (fun c eq isInit => by
               subst isInit
               exact (calm ref.task entry code lookup ph).elim)
             (fun eq => by cases eq))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;>
           first | trivial | exact out none none (fun c eq => by cases eq) (fun _ => by rw [ph]; rfl))

/-- Every accepted scheduling decision is a context frame. -/
theorem ctxFrame_schedule {s u : KernelState} {tid es} (ready : Files.DeliveryReady s.external)
    (quiet : Cleanup.Pid1SignalsQuiet s.external) (facts : Pid1ProcessFacts s.external)
    (calm : ∀ task entry code, s.external.task? pid1 = some task →
      task.phase ≠ .interrupted entry code)
    (step : Engine.step P s (.schedule tid) = .next u es) : CtxFrame s u := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post P tid ready quiet facts calm
  rw [step] at post
  exact post

end ProvableZdr.Gate.Proof.Coverage
