import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseDelivery

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Sub.ChildExecPath

private def Post : Step.Result → Prop
  | .next u _ => Batch.TaskPhases u
  | _ => True

private theorem kill_idle {s : KernelState} {t pid status}
    (ready : Files.DeliveryReady s.external) (idle : Rows none s.external) : Post
    (match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
     | .next u es => if (u.external.task? t).any (·.exitWork.isSome) then
         .next {u with external.current := some t} es else .next u es
     | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    obtain ⟨proc, _, _, eq⟩ := fatal_group ready ran
    have rows : Rows none u.external := eq ▸ idle.phaseFrame (PhaseFrame.groupExit _ _ _ _ _)
    dsimp only
    split <;> exact iff_rows.mpr rows.select
  | _ => trivial

set_option maxHeartbeats 1200000 in
/-- Follow both halves of Engine.schedule. On every path reaching finish the
outgoing task has either been parked or was already inactive. -/
private theorem schedule_post {s : KernelState} (p : Machine.Platform) (t : Tid)
    (ready : Files.DeliveryReady s.external) (old : Batch.TaskPhases s) :
    Post (Engine.schedule p s t) := by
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
        | some context => return Engine.deliverSignals p {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (kept : Switch s.external k) (idle : Rows none k) (i j) :
          Post (finish k i j) := by
        let selected := ({k with current := some t} : KernelData)
        have before := kept.ready ready
        have live : Files.DeliveryReady selected := ⟨before.root, before.init, before.actions⟩
        unfold finish
        simp only [Id.run]
        split
        · exact iff_rows.mpr idle.select
        · split
          · exact kill_idle (s := {s with external := selected}) live idle
          · cases i with
            | none => exact iff_rows.mpr idle.select
            | some c =>
              let a := {ref.task with phase := Task.Phase.user}
              let v := {c.installUser s with external := selected.setTask t a}
              have on : v.external.current = some t := rfl
              have live' : Files.DeliveryReady v.external := by
                refine ⟨live.root, ?_, live.actions⟩
                change ((selected.setTask t a).task? pid1).map Task.process = _
                rw [task?_setTask]
                split
                · subst t
                  exact target.symm.trans ready.init
                · exact live.init
              change Post (Engine.deliverSignals p v t [] j)
              cases ran : Engine.deliverSignals p v t [] j with
              | next after_ es =>
                apply iff_rows.mpr (delivery live' on _ ran)
                exact Rows.set (k := selected) idle.select rfl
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
      have out (i j) : Post (outgoing i j) := by
        have init := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch
          ProvableZdr.Gate.Proof.KernelFrame.Switch.initial) s.external
        have parked {id task} (sel : s.external.current = some id) (found : s.external.task? id = some task) :=
          let a := {Rseq.scheduleRefresh task with phase := Task.Phase.parked (Machine.ThreadContext.capture s)}
          let kept := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch
            ProvableZdr.Gate.Proof.KernelFrame.Switch.set) init id a
            (by rw [found]; rfl) (by rw [found]; rfl)
          have rows : Rows none (s.external.setTask id a) := by
            intro q v hit
            rw [task?_setTask] at hit
            split at hit
            · cases hit; trivial
            · exact (Rows.peers (sel ▸ iff_rows.mp old)) q (Ne.symm (by assumption)) v hit
          tail _ kept rows i j
        have off {id task} (sel : s.external.current = some id) (found : s.external.task? id = some task)
            (quiet : Allowed none id task.phase) : Post (finish s.external i j) := by
          apply tail _ init _ i j
          apply Rows.inactive (sel ▸ iff_rows.mp old)
          intro v row
          cases Option.some.inj (found.symm.trans row)
          exact quiet
        unfold outgoing
        simp only [Id.run]
        cases sel : s.external.current with
        | none => exact tail _ init (sel ▸ iff_rows.mp old) i j
        | some id =>
          dsimp only
          cases row : s.external.task? id with
          | none => trivial
          | some a =>
            dsimp only
            cases ph : a.phase <;> dsimp only <;> try trivial <;> try exact off sel row (by simp only [ph, Allowed]; trivial)
            split
            · trivial
            · split
              · trivial
              · split
                · trivial
                · exact parked sel row
            all_goals exact off sel row (by simp [ph, Allowed])
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

theorem schedule {s u : KernelState} {tid es} (mi : MachineInv s) (old : Batch.TaskPhases s)
    (edge : Engine.step P s (.schedule tid) = .next u es) : Batch.TaskPhases u := by
  simp only [Engine.step] at edge
  split at edge <;> try contradiction
  have post := schedule_post P tid (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) old
  rwa [edge] at post

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
