import ProvableZdr.Gate.Proof.Machine.Extra.ChildDelivery
import ProvableZdr.Gate.Proof.Machine.Extra

/-! Scheduler case analysis. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem scheduleSafe.groupExit {s : KernelState} {tid pid status proc}
    (group : s.external.process? pid = some proc) (other : pid ≠ .namespaceInit)
    (peer : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit) :
    Quiet.SafeResult (match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next next events => if (next.external.task? tid).any (·.exitWork.isSome) then
          .next {next with external.current := some tid} events else .next next events
      | r => r) := by
  obtain ⟨t, found, init⟩ := peer
  rw [Files.fatal_delivery_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, fatal_with_peer _ _ group
    (Procs.fatal_has_peer found init other) (by simp [ProcessId.requireNotGlobalInit, other])]
  split <;> trivial

set_option maxHeartbeats 1200000 in
theorem schedule_of_source {h s w} (t : Tid) (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Quiet.SafeResult (Engine.step P s (.schedule t)) := by
  let post (r : Step.Result) := Engine.step P s (.schedule t) = r → Quiet.SafeResult r
  suffices post (Engine.step P s (.schedule t)) from this rfl
  change post (if _ then .reject else Engine.schedule P s t)
  split
  · intro _; trivial
  unfold Engine.schedule
  simp only [Id.run]
  have reject : post .reject := fun _ => True.intro
  have next (u es) : post (.next u es) := fun _ => True.intro
  cases ht : s.external.taskAt? t with
  | none => exact reject
  | some ref =>
    dsimp only
    have target : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | apply next | exact reject
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; exact reject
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
        | some context => return Engine.deliverSignals P {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      let peer (k : KernelData) := ∃ a, k.task? pid1 = some a ∧ a.process = .namespaceInit
      obtain ⟨parent, pf, init, _, _⟩ := inv.endpoint.pid1Process.task
      have base : peer s.external := ⟨parent, pf, init⟩
      have tail (k : KernelData) (grp : k.processes = s.external.processes) (alive : peer k) (i j) :
          post (finish k i j) := by
        unfold finish
        simp only [Id.run]
        split
        · apply next
        · split
          · rename_i status exiting
            obtain ⟨proc, got, dying⟩ := Option.bind_eq_some_iff.mp exiting
            have other : ref.task.process ≠ .namespaceInit := by
              intro same
              obtain ⟨p, found, live, _⟩ := inv.endpoint.pid1Process.group
              rw [same, found] at got
              cases got
              rw [live] at dying
              contradiction
            intro _
            apply scheduleSafe.groupExit (s := {s with external := {k with current := some t}}) (proc := proc) _ other alive
            simpa only [KernelData.process?, grp] using got
          · cases i with
            | none => apply next
            | some c =>
              let u : KernelState := {c.installUser s with external :=
                ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}
              have row : u.external.task? t = some {ref.task with phase := .user} := by simp [u, task?_setTask]
              change post (Engine.deliverSignals P u t [] j)
              cases pending : ref.task.signalPending with
              | true =>
                have child : t ≠ pid1 := by
                  intro eq
                  have hit : s.external.task? pid1 = some ref.task := (congrArg s.external.task? eq).symm.trans target
                  have quiet := inv.endpoint.pid1Quiet.not_pending hit
                  simp [quiet] at pending
                intro _
                obtain ⟨_, facts⟩ := src.machine.procs
                obtain ⟨proc, group⟩ := Procs.row_process facts.tasks target
                have installedGroup : u.external.process? ref.task.process = some proc := by
                  change k.processes.get? ref.task.process = some proc
                  rw [grp]
                  exact group
                have other : ref.task.process ≠ .namespaceInit := by
                  rw [facts.leaders _ _ target]
                  exact fun eq => child (congrArg ProcessId.leaderTid eq)
                obtain ⟨parent, lookup, identity⟩ := alive
                have peerRow : u.external.task? pid1 = some parent := by
                  simp only [u, task?_setTask, ite_eq_right child]
                  exact lookup
                have refresh := src.machine.childCalls.refresh facts.tasks target
                exact Extra.KernelStop.childDelivery row installedGroup refresh other
                  (by rw [peerRow]; exact congrArg some identity)
                  (src.machine.defaultActions _ _ group)
                  (src.extra.stop.signals t ref.task proc target group) [] j
              | false =>
                have mi := src.machine
                obtain ⟨_, facts⟩ := mi.procs
                have refresh := mi.childCalls.refresh facts.tasks target
                have quiet : ({ref.task with phase := .user} : LinuxUser.Task).signalPending = false := pending
                rw [VM.deliverSignals_quiet (by simp [row, quiet]) (by simp [row, refresh]) [] j]
                rcases j with _ | ⟨_,_⟩ <;> apply next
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
      have out (i j) : post (outgoing i j) := by
        have parked {id task} (found : s.external.task? id = some task) :
            peer (s.external.setTask id {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) := by
          unfold peer
          by_cases same : id = pid1
          · subst id
            rw [pf] at found
            cases found
            exact ⟨{Rseq.scheduleRefresh parent with phase := .parked (Machine.ThreadContext.capture s)},
              by simp [task?_setTask], init⟩
          · exact ⟨parent, by simp [task?_setTask, same, pf], init⟩
        unfold outgoing
        simp only [Id.run]
        cases sel : s.external.current with
        | none => exact tail _ rfl base _ _
        | some id =>
          dsimp only
          cases hit : s.external.task? id with
          | none => exact reject
          | some task =>
            dsimp only
            cases phase : task.phase <;> dsimp only <;> first | exact reject | exact tail _ rfl base _ _ | skip
            split
            · exact reject
            · rw [src.extra.stop.liveDebug sel hit phase]
              split
              · contradiction
              · split
                · exact reject
                · exact tail (s.external.setTask id {Rseq.scheduleRefresh task with
                    phase := .parked (Machine.ThreadContext.capture s)}) rfl (parked hit) i j
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | exact reject
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | exact reject | exact out none none)

end ProvableZdr.Gate.Proof
