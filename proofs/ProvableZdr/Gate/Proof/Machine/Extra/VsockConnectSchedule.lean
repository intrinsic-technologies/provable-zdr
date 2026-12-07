import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectHolder
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule

namespace ProvableZdr.Gate.Proof.VsockConnect
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem Kept.wake (k : KernelData) (id : Tid) (flag : Task → Bool) :
    Kept k (k.modifyTask id fun t => {t with sharedSignalWake := flag t}) :=
  (Kept.refl k).modify _ _ (fun old _ hit held => ⟨old,hit,held⟩)

theorem Kept.scan {k u : KernelData} (edits : KernelFrame.Scan k u) : Kept k u := by
  induction edits with
  | refl => exact .refl _
  | clearWake => exact .wake _ _ _
  | @dequeue k id t _ row info =>
    unfold Files.dequeueSignal
    split
    · apply Kept.trans _ (Kept.wake _ _ _)
      exact Kept.set (fun _ held => ⟨t,row,held⟩)
    · exact (Kept.tables rfl).trans (Kept.wake _ _ _)
  | fatal ready edge =>
    obtain ⟨_,_,_,eq⟩ := KernelFrame.fatal_group ready edge
    rw [eq]
    exact .groupExit _ _ _ _
  | trans _ _ one two => exact one.trans two

theorem Kept.delivery {s u : KernelState} {tid es out intr} (ready : Files.DeliveryReady s.external)
    (inactive : ∀ task, s.external.task? tid = some task → task.rseq = none)
    (edge : Engine.deliverSignals P s tid es intr = .next u out) : Kept s.external u.external := by
  obtain ⟨v,events,scan,ret⟩ := KernelFrame.delivery_end ready edge
  have prev := Kept.scan scan
  cases row : v.external.task? tid with
  | some task =>
    rcases Files.unregistered_user_return row (scan.unregistered _ inactive _ row) ret with eq | eq
    · rw [eq]; exact prev
    · rw [eq]
      exact prev.modify _ _ (fun old _ hit held => prev _ _ ⟨old,hit,held⟩)
  | none =>
    simp [Rseq.onUserReturn,Rseq.refreshIfNotified,row] at ret
    obtain ⟨rfl,_⟩ := ret
    exact prev

private def post (k : KernelData) : Step.Result → Prop
  | .next u _ => Kept k u.external
  | _ => True

private theorem ready_set {k : KernelData} (ready : Files.DeliveryReady k) {id old new}
    (row : k.task? id = some old) (proc : new.process = old.process) : Files.DeliveryReady (k.setTask id new) := by
  refine ⟨ready.root, ?_, ready.actions⟩
  rw [task?_setTask]
  split
  · rename_i same; subst id
    simpa only [row, Option.map_some, proc] using ready.init
  · exact ready.init

private theorem kill {b : KernelData} {s : KernelState} {t pid status} (kept : Kept b s.external)
    (ready : Files.DeliveryReady s.external) : post b (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? t).any (·.exitWork.isSome) then
          .next {u with external.current := some t} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    obtain ⟨proc,_,_,eq⟩ := KernelFrame.fatal_group ready ran
    have after : Kept b u.external := eq ▸ kept.trans (Kept.groupExit _ _ proc _)
    dsimp only
    split
    · exact after.trans (Kept.tables rfl)
    · exact after
  | _ => trivial

set_option maxHeartbeats 1400000 in
private theorem schedule_post {s : KernelState} (mi : MachineInv s) (t : Tid) :
    post s.external (Engine.schedule P s t) := by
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
      cases ref.task.phase <;> first | exact Kept.refl _ | trivial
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
      have tail (k : KernelData) (kept : Kept s.external k) (ok : Files.DeliveryReady k)
          (target : k.task? t = some ref.task) (i j) : post s.external (finish k i j) := by
        let selected : KernelData := {k with current := some t}
        have prev : Kept s.external selected := kept.trans (Kept.tables rfl)
        have ready' : Files.DeliveryReady selected := ⟨ok.root,ok.init,ok.actions⟩
        unfold finish
        simp only [Id.run]
        split
        · exact prev
        · split
          · exact kill (s := {s with external := selected}) prev ready'
          · cases i with
            | none => exact prev
            | some c =>
              let next := {c.installUser s with external := selected.setTask t {ref.task with phase := .user}}
              change post _ (Engine.deliverSignals P next t [] j)
              cases edge : Engine.deliverSignals P next t [] j with
              | next u es =>
                apply Kept.trans (m := next.external) (prev.trans (Kept.set (t := {ref.task with phase := .user}) (fun _ held => by cases held)))
                apply Kept.delivery (s := next) (ready_set ready' target rfl) _ edge
                intro v row
                change (selected.setTask t {ref.task with phase := .user}).task? t = some v at row
                simp only [task?_setTask,ite_true,Option.some.injEq] at row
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
          have different : id ≠ t := by rintro rfl; exact current (beq_iff_eq.mpr prior)
          let parkedTask := {Rseq.scheduleRefresh task with phase := Task.Phase.parked (Machine.ThreadContext.capture s)}
          apply tail (s.external.setTask id parkedTask) (Kept.set (t := parkedTask) (fun _ held => by cases held)) (ready_set ready row rfl) _ i j
          simpa only [task?_setTask,ite_eq_right different] using found
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ (.refl _) ready found i j | exact parked (by assumption) (by assumption) | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

theorem Kept.schedule {s u tid es} (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es) :
    Kept s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have kept := schedule_post mi tid
  rwa [step] at kept

end ProvableZdr.Gate.Proof.VsockConnect
