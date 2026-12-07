import ProvableZdr.Gate.Proof.Files.DefaultDelivery

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Files

/-- Saving an outgoing context and installing an incoming one keeps the
thread groups as well as the file and socket resources. -/
structure Switch (k u : KernelData) : Prop where
  fields : u = {k with tasks := u.tasks, current := u.current}
  rseq : ∀ tid, (u.task? tid).bind Task.rseq = (k.task? tid).bind Task.rseq
  resources : CopyFrame k u
  host : u.hostFacts = k.hostFacts
  groups : u.processes = k.processes
  thread : ∀ tid, (u.task? tid).map Task.process = (k.task? tid).map Task.process

private theorem Switch.initial (k : KernelData) : Switch k k :=
  ⟨rfl, fun _ => rfl, .refl _,rfl,rfl,fun _ => rfl⟩

private theorem Switch.current {k u : KernelData} (prior : Switch k u) (current : Option Tid) :
    Switch k {u with current} :=
  ⟨congrArg (fun v : KernelData => {v with current}) prior.fields, prior.rseq, prior.resources.trans ⟨rfl,rfl,fun h => ⟨h.tree,h.cwd,h.opened,h.spaces,h.execs⟩⟩,
    prior.host,prior.groups,prior.thread⟩

private theorem Switch.set {k u : KernelData} (prior : Switch k u) (tid : Tid) (task : Task)
    (same : (k.task? tid).map Task.process = some task.process)
    (reg : (k.task? tid).bind Task.rseq = task.rseq) : Switch k (u.setTask tid task) := by
  refine ⟨congrArg (fun v : KernelData => v.setTask tid task) prior.fields, ?_,
    prior.resources.trans (.setTask _ _ _),prior.host,prior.groups,?_⟩
  · intro other
    rw [task?_setTask]
    split
    · subst other; exact reg.symm
    · exact prior.rseq _
  intro other
  rw [task?_setTask]
  split
  · subst other; exact same.symm
  · exact prior.thread _

theorem Switch.ready {k u : KernelData} (prior : Switch k u) (old : DeliveryReady k) :
    DeliveryReady u := by
  refine ⟨prior.host ▸ old.root,(prior.thread _).trans old.init,?_⟩
  intro id p got
  exact old.actions _ _ (by simpa only [KernelData.process?, prior.groups] using got)

/-- The part after saving and installing contexts is either signal delivery or a fatal exit. -/
inductive SwitchEnd (k : KernelData) : KernelData → Prop where
  | switched {u} : Switch k u → SwitchEnd k u
  | delivered {s u : KernelState} {p tid es out intr} : Switch k s.external →
      Engine.deliverSignals p s tid es intr = .next u out → SwitchEnd k u.external
  | killed {s u : KernelState} {pid status es} : Switch k s.external →
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status = .next u es →
      ∀ sel, SwitchEnd k {u.external with current := sel}

/-- Continuations of a context switch, all at the platform that performed the switch. -/
structure SwitchCases (p : Machine.Platform) (k : KernelData) (R : KernelData → Prop) : Prop where
  switched {u} : Switch k u → R u
  delivered {s u : KernelState} {tid es out intr} : Switch k s.external →
    Engine.deliverSignals p s tid es intr = .next u out → R u.external
  killed {s u : KernelState} {pid status es} : Switch k s.external →
    (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status = .next u es →
    ∀ sel, R {u.external with current := sel}

private def switchPost (R : KernelData → Prop) : Step.Result → Prop
  | .next u _ => R u.external
  | _ => True

private theorem deliver {k : KernelData} {s : KernelState} {p t es intr R} (w : SwitchCases p k R) (h : Switch k s.external) :
    switchPost R (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out => exact w.delivered h run
  | _ => trivial

private theorem kill {k : KernelData} {s : KernelState} {tid pid status p R} (w : SwitchCases p k R) (h : Switch k s.external) :
    switchPost R (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    dsimp only
    split
    · exact w.killed h ran (some tid)
    · exact w.killed h ran u.external.current
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} {p : Machine.Platform} {R} (w : SwitchCases p s.external R) (t : Tid) :
    switchPost R (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have target : (s.external.task? t).map Task.process = some ref.task.process := by
      rw [show s.external.task? t = some ref.task from Option.get_mem ref.present]; rfl
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact w.switched (.initial _) | trivial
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
      have tail (k : KernelData) (kept : Switch s.external k) (i j) : switchPost R (finish k i j) := by
        have selected := kept.current (some t)
        unfold finish
        simp only [Id.run]
        split
        · exact w.switched selected
        · split
          · exact kill (s := {s with external := {k with current := some t}}) w selected
          · cases i with
            | none => exact w.switched selected
            | some c =>
              apply deliver (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) w _
              exact selected.set t _ target (by rw [show s.external.task? t = some ref.task from Option.get_mem ref.present]; rfl)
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
      have out (i j) : switchPost R (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task) :
            Switch s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          (Switch.initial _).set tid _ (by rw [found]; rfl) (by rw [found]; rfl)
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ (.initial _) _ _ | exact tail _ (parked (by assumption)) _ _ | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

theorem switch_end_of {s u : KernelState} {tid es R} (w : SwitchCases P s.external R)
    (step : Engine.step P s (.schedule tid) = .next u es) : R u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post w tid
  rwa [step] at post

theorem switch_end {s u : KernelState} {tid es}
    (step : Engine.step P s (.schedule tid) = .next u es) : SwitchEnd s.external u.external :=
  switch_end_of (R := SwitchEnd s.external) ⟨.switched, .delivered, .killed⟩ step

end ProvableZdr.Gate.Proof.KernelFrame
