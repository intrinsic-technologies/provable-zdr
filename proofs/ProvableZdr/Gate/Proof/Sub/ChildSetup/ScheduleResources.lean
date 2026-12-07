import ProvableZdr.Gate.Proof.Sub.ChildSetup.ResourceDelivery
import ProvableZdr.Gate.Proof.Machine.Extra.Schedule

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources
open Spec Spec.Gate LinuxUser LinuxUserProofs

private def post (k : KernelData) : Step.Result → Prop
  | .next u _ => MarkerResources k u.external
  | _ => True

private theorem select (k : KernelData) (cur : Option Tid) : MarkerResources k {k with current := cur} :=
  ⟨rfl,rfl,fun _ => rfl,fun _ _ _ hit _ => hit⟩

set_option maxHeartbeats 1200000 in
private theorem scheduleResources {s : KernelState} (mi : MachineInv s) (t : Tid) :
    post s.external (Engine.schedule P s t) := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have readySet {k : KernelData} (ok : Files.DeliveryReady k) {id before after_} (found : k.task? id = some before)
      (same : after_.process = before.process) : Files.DeliveryReady (k.setTask id after_) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Schedule ProvableZdr.Gate.Proof.Extra.KernelStop.ready_set) ok found same
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have found : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact refl _ | trivial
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
      have tail (k : KernelData) (rows : MarkerResources s.external k) (ok : Files.DeliveryReady k)
          (target : k.task? t = some ref.task) (i j) : post s.external (finish k i j) := by
        let selected : KernelData := {k with current := some t}
        have moved := rows.trans (select k (some t))
        have armed : Files.DeliveryReady selected := ⟨ok.root,ok.init,ok.actions⟩
        have still : selected.task? t = some ref.task := target
        unfold finish
        simp only [Id.run]
        split
        · exact moved
        · split
          · rename_i status pending
            cases killed : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := selected} ref.task.process status with
            | next u es =>
              obtain ⟨_,_,_,eq⟩ := KernelFrame.fatal_group armed killed
              have dead : MarkerResources s.external u.external := moved.trans (eq ▸ groupExit ..)
              dsimp only
              split <;> first | exact dead | exact dead.trans (select _ _)
            | _ => trivial
          · cases i with
            | none => exact moved
            | some context =>
              let fresh := {ref.task with phase := .user}
              let next : KernelState := {context.installUser s with external := selected.setTask t fresh}
              change post s.external (Engine.deliverSignals P next t [] j)
              cases ran : Engine.deliverSignals P next t [] j with
              | next u es =>
                apply (moved.trans (setTask still fresh rfl)).trans
                apply delivery (s := next) (readySet armed still rfl) _ ran
                intro v hit
                change (selected.setTask t fresh).task? t = some v at hit
                simp [task?_setTask] at hit
                subst v
                exact mi.childCalls.rseq t ref.task found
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
      have out (i j) : post s.external (outgoing i j) := by
        have parked {id task} (prior : s.external.current = some id) (row : s.external.task? id = some task) :
            post s.external (finish (s.external.setTask id {Rseq.scheduleRefresh task with
              phase := .parked (Machine.ThreadContext.capture s)}) i j) := by
          have different : id ≠ t := fun eq => current (beq_iff_eq.mpr (eq ▸ prior))
          let next := {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}
          apply tail _ (setTask row next rfl) (readySet ready row rfl) _ i j
          simpa only [task?_setTask, ite_eq_right different] using found
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ (refl _) ready found i j | exact parked (by assumption) (by assumption) | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext,ite_true] <;> first | trivial | exact out none none)

/-- Across any accepted scheduler switch, the file-table and cwd identifiers
of both tasks, all descriptor tables, and the full pipe descriptions survive. -/
theorem schedule {s u : KernelState} {t es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule t) = .next u es) : MarkerResources s.external u.external := by
  have frame := scheduleResources mi t
  simp only [Engine.step] at step
  split at step <;> try contradiction
  rwa [step] at frame

end ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources
