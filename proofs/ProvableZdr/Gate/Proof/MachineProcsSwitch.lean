import ProvableZdr.Gate.Proof.MachineProcsDelivery

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

private def switchPost (child : Option Tid) : Step.Result → Prop
  | .next u _ => Facts u.external child
  | _ => True

private theorem readySet {k : KernelData} {tid task} (ready : Files.DeliveryReady k)
    (found : k.task? tid = some task) (next : Task) (group : next.process = task.process) :
    Files.DeliveryReady (k.setTask tid next) := by
  refine ⟨ready.root, ?_, ready.actions⟩
  rw [task?_setTask]
  split
  · subst tid
    have old := ready.init
    rw [found] at old
    exact (congrArg some group).trans old
  · exact ready.init

private theorem deliver {s : KernelState} {p t es intr child} (old : Facts s.external child)
    (empty : s.external.pendingExecs.isEmpty = true) (ready : Files.DeliveryReady s.external) :
    switchPost child (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out => exact old.delivery empty ready run
  | _ => trivial

private theorem kill {s : KernelState} {tid pid status child}
    (old : Facts {s.external with current := none} child)
    (empty : s.external.pendingExecs.isEmpty = true) (ready : Files.DeliveryReady s.external) :
    switchPost child (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    have kept := Facts.fatalFromIdle old empty ready ran
    dsimp only
    split
    · rename_i work
      cases found : u.external.task? tid with
      | none => simp [found] at work
      | some task =>
      have staged : task.exitWork.isSome = true := by simpa [found] using work
      apply kept.select (target := task) found
      · intro e w blocked
        simp [Task.exitWork, blocked] at staged
      · intro exec
        simp [Task.exitWork, exec] at staged
      · cases phase : task.phase <;> first | rfl | simp [Task.exitWork, phase] at staged
    · exact kept
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} (p : Machine.Platform) (t : Tid) {child}
    (old : Facts s.external child) (empty : s.external.pendingExecs.isEmpty = true)
    (ready : Files.DeliveryReady s.external) : switchPost child (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have target : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact old | trivial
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
      have tail (k : KernelData) (facts : Facts k child) (next : Files.DeliveryReady k)
          (noExec : k.pendingExecs.isEmpty = true) (found : k.task? t = some ref.task)
          (i : Option Machine.ThreadContext) (j)
          (blocked : ∀ e w, ref.task.phase = .blocked e w →
            ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true)
          (idle : ref.task.phase.syscallEntry? = none)
          (incoming : i.isSome = true → phaseKind ref.task.phase = .calm) :
          switchPost child (finish k i j) := by
        have select (can : ∀ e w, ref.task.phase ≠ .blocked e w) :
            Facts {k with current := some t} child :=
          facts.select found can (fun h => (facts.noExec_of_empty noExec found h).elim) idle
        have selectedReady : Files.DeliveryReady {k with current := some t} :=
          ⟨next.root, next.init, next.actions⟩
        unfold finish
        simp only [Id.run]
        split
        · rename_i exitWork
          exact select (fun _ _ phase => by simp [Task.exitWork, phase] at exitWork)
        · split
          · exact kill (s := {s with external := {k with current := some t}}) facts.idle noExec selectedReady
          · rename_i noStatus
            have selected := select (fun e w phase => by
              obtain ⟨st, status⟩ := Option.isSome_iff_exists.mp (blocked e w phase)
              exact noStatus st status)
            cases i with
            | none => exact selected
            | some c =>
              have kind := incoming rfl
              let updated := {ref.task with phase := Task.Phase.user}
              have kept := selected.setTask_view (t := ref.task) found updated (by
                simp only [updated, rowView, kind]
                rfl) (.inl rfl)
              exact deliver (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t updated})
                kept noExec (readySet selectedReady found updated rfl)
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
      have out (i : Option Machine.ThreadContext) (j)
          (blocked : ∀ e w, ref.task.phase = .blocked e w →
            ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true)
          (idle : ref.task.phase.syscallEntry? = none)
          (incoming : i.isSome = true → phaseKind ref.task.phase = .calm) :
          switchPost child (outgoing i j) := by
        let park (task : Task) := {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}
        have parked {tid task} (found : s.external.task? tid = some task) (phase : task.phase = .user) :
            Facts (s.external.setTask tid (park task)) child := by
          exact old.schedule_refresh found _ (by rw [phase]; rfl) (.inl rfl)
        have still {tid : Tid} (cur : s.external.current = some tid) (new : Task) :
            (s.external.setTask tid new).task? t = some ref.task := by
          rw [task?_setTask, ite_eq_right, target]
          intro eq
          subst tid
          exact current (by simp [cur])
        have afterPark {tid task} (cur : s.external.current = some tid)
            (found : s.external.task? tid = some task) (user : task.phase = .user) :
            switchPost child (finish (s.external.setTask tid (park task)) i j) :=
          tail _ (parked found user) (readySet ready found (park task) rfl)
            empty (still cur _) i j blocked idle incoming
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ old ready empty target i j blocked idle incoming
          | exact afterPark (by assumption) (by assumption) (by assumption)
          | trivial
          | split
      cases ph : ref.task.phase with
      | parked c =>
        apply out (some c) none <;> simp [ph, Task.Phase.syscallEntry?, phaseKind]
      | interrupted e code =>
        apply out (some (e.complete code.result)) (some (e.context.get .rax, code)) <;>
          simp [ph, Task.Phase.syscallEntry?, phaseKind]
      | starting _ _ | exiting _ | exec =>
        apply out none none <;> simp [ph, Task.Phase.syscallEntry?, phaseKind]
      | blocked e w =>
        by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true
        · simp only [ext, ite_true, pure_bind]
          apply out none none <;> simp [ph, ext, Task.Phase.syscallEntry?, phaseKind]
        · simp only [ext]
          trivial
      | user | syscall _ | trapped _ => trivial

/-- Every accepted switch preserves the reached process facts, including fatal delivery from
a blocked member of a group committed to exit. -/
theorem Facts.schedule {s u : KernelState} {tid es child} (old : Facts s.external child)
    (empty : s.external.pendingExecs.isEmpty = true) (ready : Files.DeliveryReady s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : Facts u.external child := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post P tid old empty ready
  rw [step] at post
  exact post

end ProvableZdr.Gate.Proof.Procs
