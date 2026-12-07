import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleDelivery
import ProvableZdr.Gate.Proof.Machine.Extra.CopyRanges

/-! The switch follows KernelFrame.Switch, with the source of
every saved or installed CPU context kept alongside the resource frame. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs SavedDebug

private def live (s : KernelState) : Prop :=
  ∀ id t, s.external.task? id = some t → t.phase = .user → s.external.current = some id →
    Machine.debugPending s = false

private def post (base : KernelData) : Step.Result → Prop
  | .next u _ => ScheduleState base u.external ∧ live u
  | _ => True

private theorem idle {s : KernelState} {k : KernelData} {tid t} (selected : k.current = some tid)
    (found : k.task? tid = some t) (dead : t.phase ≠ .user) : live {s with external := k} := by
  intro id v row user cur
  have eq : tid = id := Option.some.inj (selected.symm.trans cur)
  subst id
  exact (dead ((Option.some.inj (found.symm.trans row)) ▸ user)).elim

private theorem ready_set {k : KernelData} (ready : Files.DeliveryReady k) {id old new}
    (row : k.task? id = some old) (proc : new.process = old.process) : Files.DeliveryReady (k.setTask id new) := by
  refine ⟨ready.root, ?_, ready.actions⟩
  rw [task?_setTask]
  split
  · rename_i same; subst id
    simpa only [row, Option.map_some, proc] using ready.init
  · exact ready.init

private theorem kill {b : KernelData} {s : KernelState} {t pid status} (state : ScheduleState b s.external)
    (ready : Files.DeliveryReady s.external) : post b (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? t).any (·.exitWork.isSome) then
          .next {u with external.current := some t} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    obtain ⟨after, cleared⟩ := state.fatal ready ran
    dsimp only
    split
    · rename_i exiting
      cases row : u.external.task? t with
      | none => simp [row] at exiting
      | some task =>
        refine ⟨after.current _, idle (s := u) rfl row ?_⟩
        intro user
        simp [row, Task.exitWork, user] at exiting
    · exact ⟨after, fun _ _ _ _ cur => by rw [cleared] at cur; contradiction⟩
  | _ => trivial

set_option maxHeartbeats 1600000 in
private theorem schedule_post {h s} (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (t : Tid) : post s.external (Engine.schedule P s t) := by
  let initial : ScheduleState s.external s.external := ⟨Resources.initial stop noStart, saved_of_stop stop⟩
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have found : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact ⟨initial, fun _ _ row phase selected => stop.liveDebug selected row phase⟩ | trivial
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
        | some context => return Engine.deliverSignals P {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (state : ScheduleState s.external k) (ok : Files.DeliveryReady k)
          (target : k.task? t = some ref.task) (i j) (off : ref.task.phase ≠ .user)
          (ctx : ∀ c, i = some c → clear c) : post s.external (finish k i j) := by
        let selected : KernelData := {k with current := some t}
        have kept := state.current (some t)
        have ready' : Files.DeliveryReady selected := ⟨ok.root, ok.init, ok.actions⟩
        have inactive (v : Task) (row : (selected.setTask t {ref.task with phase := .user}).task? t = some v) :
            v.rseq = none := by
          simp [task?_setTask] at row
          subst v; exact mi.childCalls.rseq t ref.task found
        unfold finish
        simp only [Id.run]
        split
        · exact ⟨kept, idle (s := s) rfl target off⟩
        · split
          · exact kill (s := {s with external := selected}) kept ready'
          · cases i with
            | none => exact ⟨kept, idle (s := s) rfl target off⟩
            | some c =>
              let installed := {c.installUser s with external := selected.setTask t {ref.task with phase := .user}}
              have next := kept.install target
              have armed : Files.DeliveryReady installed.external := ready_set ready' target rfl
              change post _ (Engine.deliverSignals P installed t [] j)
              cases edge : Engine.deliverSignals P installed t [] j with
              | next u es =>
                exact ⟨next.delivery armed inactive edge, fun _ _ _ _ _ => (delivery_debug armed edge).trans (ctx c rfl)⟩
              | _ => trivial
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
      have out (i j) (off : ref.task.phase ≠ .user) (ctx : ∀ c, i = some c → clear c) :
          post s.external (outgoing i j) := by
        have parked {id task} (prior : s.external.current = some id) (row : s.external.task? id = some task)
            (debug : ¬ Machine.debugPending s = true) :
            post s.external (finish (s.external.setTask id {Rseq.scheduleRefresh task with
              phase := .parked (Machine.ThreadContext.capture s)}) i j) := by
          have different : id ≠ t := by rintro rfl; exact current (beq_iff_eq.mpr prior)
          apply tail _ (initial.park row (Bool.eq_false_iff.mpr debug)) (ready_set ready row rfl) _ i j off ctx
          simpa only [task?_setTask, ite_eq_right different] using found
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ initial ready found i j off ctx
          | exact parked (by assumption) (by assumption) (by assumption)
          | trivial
          | split
      have saved := initial.saved _ _ found
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none (by simp [ph]) (fun _ eq => by cases eq)
        | (rename_i ctx; exact out (some ctx) none (by simp [ph]) (by rintro _ ⟨⟩; simpa [ph, savedClear] using saved))
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code))
            (by simp [ph]) (by rintro _ ⟨⟩; change clear entry.context; simpa [ph, savedClear] using saved))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none (by simp [ph]) (fun _ eq => by cases eq))

/-- All stop facts after the accepted scheduler edge, including parked CPU
contexts, blocked transfer ranges and waits staged by fatal delivery. -/
theorem schedule_step {h s u t es} (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (step : Engine.step P s (.schedule t) = .next u es) : KernelStop (h ++ [⟨s, .schedule t, u, es⟩]) u := by
  have frame := KernelFrame.schedule mi step
  have post := schedule_post stop mi noStart t
  simp only [Engine.step] at step
  split at step <;> try contradiction
  rw [step] at post
  obtain ⟨state, now⟩ := post
  apply state.resources.stop stop frame.tasks.exe (debug_of_saved state.saved now)
    (fun _ _ _ row entry => issue_of_kept stop _ _ frame.tasks row entry)
  intro id old new e w _ _ _ _ space _ uses args
  have fs := congrArg KernelData.fileSystem frame.stored.fields
  have area : u.external.space? new.space = s.external.space? old.space := by
    simp only [KernelData.space?, frame.stored.spaces, space]
  exact waitArgs_of_space area fs args

end ProvableZdr.Gate.Proof.Extra.KernelStop
