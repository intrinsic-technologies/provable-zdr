import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.DeliveryWait

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

namespace WaitFree

private def post (tid : Tid) : Step.Result → Prop
  | .next u _ => WaitFree tid u.external
  | _ => True

private theorem deliverWait {s : KernelState} {tid who es intr}
    (old : WaitFree tid s.external) (ready : Files.DeliveryReady s.external) :
    post tid (Engine.deliverSignals P s who es intr) := by
  cases eq : Engine.deliverSignals P s who es intr with
  | next => exact old.delivery ready eq
  | _ => trivial

private theorem killWait {s : KernelState} {tid who pid status}
    (old : WaitFree tid s.external) (ready : Files.DeliveryReady s.external) :
    post tid (match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? who).any (·.exitWork.isSome) then
          .next {u with external.current := some who} es else .next u es
      | result => result) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    obtain ⟨_,_,_,eq⟩ := KernelFrame.fatal_group ready ran
    have kept : WaitFree tid u.external := eq ▸ old.group _ _ _
    dsimp only; split <;> exact kept
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_post {s : KernelState} {tid} (old : WaitFree tid s.external) (ready : Files.DeliveryReady s.external) (t : Tid) :
    post tid (Engine.schedule P s t) := by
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
        | some context => return Engine.deliverSignals P {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (kept : KernelFrame.Switch s.external k ∧ WaitFree tid k) (i j) : post tid (finish k i j) := by
        have selected := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch ProvableZdr.Gate.Proof.KernelFrame.Switch.current) kept.1 (some t)
        unfold finish
        simp only [Id.run]
        split
        · exact kept.2
        · split
          · exact killWait (s := {s with external := {k with current := some t}}) (who := t) kept.2 (selected.ready ready)
          · cases i with
            | none => exact kept.2
            | some c =>
              apply deliverWait (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) (who := t)
              · exact kept.2.set t _ trivial
              · have switch := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch ProvableZdr.Gate.Proof.KernelFrame.Switch.set)
                  selected t {ref.task with phase := .user} target (by rw [show s.external.task? t = some ref.task from Option.get_mem ref.present]; rfl)
                exact switch.ready ready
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
      have out (i j) : post tid (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task) :
            KernelFrame.Switch s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) ∧ WaitFree _ (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          ⟨(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch ProvableZdr.Gate.Proof.KernelFrame.Switch.set) ((privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch ProvableZdr.Gate.Proof.KernelFrame.Switch.initial) _) tid _ (by rw [found]; rfl) (by rw [found]; rfl), old.set tid _ trivial⟩
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ ⟨(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch ProvableZdr.Gate.Proof.KernelFrame.Switch.initial) _,old⟩ _ _ | exact tail _ (parked (by assumption)) _ _ | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

theorem schedule {s u : KernelState} {tid who es} (old : WaitFree tid s.external) (ready : Files.DeliveryReady s.external)
    (step : Engine.step P s (.schedule who) = .next u es) : WaitFree tid u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have next := schedule_post old ready who
  rwa [step] at next

end WaitFree
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
