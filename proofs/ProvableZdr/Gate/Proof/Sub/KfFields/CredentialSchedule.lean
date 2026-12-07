import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialReturn

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- Extend the scheduler's context-switch proof with the incoming and outgoing credential row.
The switch cases below follow KernelFrame.Switch.schedule_post. -/
private structure Save (k u : KernelData) : Prop where
  rows : Switch k u
  creds : ∀ q, KeptAt q k u

private theorem Save.initial (k : KernelData) : Save k k :=
  ⟨(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch ProvableZdr.Gate.Proof.KernelFrame.Switch.initial) k,fun _ => rfl⟩

private theorem Save.current {k u : KernelData} (h : Save k u) (tid : Option Tid) : Save k {u with current := tid} :=
  ⟨(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch ProvableZdr.Gate.Proof.KernelFrame.Switch.current) h.rows tid,h.creds⟩

private theorem Save.set {k u : KernelData} (h : Save k u) (tid : Tid) (t : Task)
    (process : (k.task? tid).map Task.process = some t.process)
    (reg : (k.task? tid).bind Task.rseq = t.rseq)
    (creds : (k.task? tid).map Task.credentials = some t.credentials) : Save k (u.setTask tid t) := by
  refine ⟨(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch ProvableZdr.Gate.Proof.KernelFrame.Switch.set)
    h.rows tid t process reg,?_⟩
  intro q
  unfold KeptAt
  rw [task?_setTask]
  split
  · rename_i eq
    subst tid
    exact creds.symm
  · exact h.creds q

private inductive ScheduleEnd (k : KernelData) : KernelData → Prop where
  | switched {u} : Save k u → ScheduleEnd k u
  | delivered {s u : KernelState} {p tid es out intr} : Save k s.external →
      Engine.deliverSignals p s tid es intr = .next u out → ScheduleEnd k u.external
  | killed {s u : KernelState} {pid status es} : Save k s.external →
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status = .next u es →
      ∀ sel, ScheduleEnd k {u.external with current := sel}

private def switchPost (k : KernelData) : Step.Result → Prop
  | .next u _ => ScheduleEnd k u.external
  | _ => True

private theorem deliver {k : KernelData} {s : KernelState} {p t es intr} (h : Save k s.external) :
    switchPost k (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out => exact .delivered h run
  | _ => trivial

private theorem kill {k : KernelData} {s : KernelState} {tid pid status} (h : Save k s.external) :
    switchPost k (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    dsimp only
    split
    · exact .killed h ran (some tid)
    · exact .killed h ran u.external.current
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} (p : Machine.Platform) (t : Tid) :
    switchPost s.external (Engine.schedule p s t) := by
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
      cases ref.task.phase <;> first | exact ScheduleEnd.switched (.initial _) | trivial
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
      have tail (k : KernelData) (kept : Save s.external k) (i j) : switchPost s.external (finish k i j) := by
        have selected := kept.current (some t)
        unfold finish
        simp only [Id.run]
        split
        · exact .switched selected
        · split
          · exact kill (s := {s with external := {k with current := some t}}) selected
          · cases i with
            | none => exact .switched selected
            | some c =>
              apply deliver (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) _
              exact selected.set t _ target (by rw [show s.external.task? t = some ref.task from Option.get_mem ref.present]; rfl)
                (by rw [show s.external.task? t = some ref.task from Option.get_mem ref.present]; rfl)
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
      have out (i j) : switchPost s.external (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task) :
            Save s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          (Save.initial _).set tid _ (by rw [found]; rfl) (by rw [found]; rfl) (by rw [found]; rfl)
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

private theorem schedule_end {s u : KernelState} {tid es}
    (step : Engine.step P s (.schedule tid) = .next u es) : ScheduleEnd s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_post (s := s) P tid
  rwa [step] at post


theorem scheduleAt (q : Tid) {s u : KernelState} {tid es} (mi : MachineInv s)
    (edge : Engine.step P s (.schedule tid) = .next u es) : KeptAt q s.external u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have ending := schedule_end edge
  generalize eq : u.external = after_ at ending ⊢
  cases ending with
  | switched h => exact h.creds q
  | @delivered v w platform t events emitted intr h delivered =>
    exact Eq.trans (deliveryAt q (h.rows.ready ready) delivered) (h.creds q)
  | killed h ran sel =>
    obtain ⟨_,_,_,eq⟩ := fatal_group (h.rows.ready ready) ran
    rw [eq]
    exact Eq.trans (groupExit ..) (h.creds q)

theorem schedule {s u : KernelState} {tid es} (mi : MachineInv s)
    (edge : Engine.step P s (.schedule tid) = .next u es) : Kept s.external u.external :=
  scheduleAt pid1 mi edge

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
