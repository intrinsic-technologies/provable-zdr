import ProvableZdr.Gate.Proof.Invariant.TimerSignalDelivery
import ProvableZdr.Gate.Proof.Invariant.NoArmedTimer

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem kill_scheduled {k : KernelData} {s : KernelState} {tid pid status}
    (frame : SignalViewAt k s.external) (fatal : FatalView k) : ViewPost k (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  have post := fatal s pid status [] false frame
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    rw [ran] at post
    dsimp only
    split <;> exact post
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedule_view {s : KernelState} (p : Machine.Platform) (t : Tid) (fp : SavedFpView p) (ready : Pid1ProcessFacts s.external) :
    ViewPost s.external (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have target : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact rfl | trivial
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
      have tail (k : KernelData) (kept : SignalViewAt s.external k) (i j) : ViewPost s.external (finish k i j) := by
        have selected : SignalViewAt s.external {k with current := some t} := kept
        unfold finish
        simp only [Id.run]
        split
        · exact kept
        · split
          · apply kill_scheduled (s := {s with external := {k with current := some t}}) selected (fatal_view_of_init ready)
          · cases i with
            | none => exact kept
            | some c =>
              apply signals_view (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) _ fp (fatal_view_of_init ready)
              exact signalView_set_after target selected _ rfl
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
      have out (i j) : ViewPost s.external (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task) :
            SignalViewAt s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          signalView_set found _ rfl
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ rfl _ _ | exact tail _ (parked (by assumption)) _ _ | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

/-- A successful schedule preserves open descriptions even when it enters
an installed signal handler or stages the exit of a dying group. -/
theorem schedule_files {s u tid es} (process : Pid1ProcessFacts s.external) (fp : SavedFpView P)
    (step : Engine.step P s (.schedule tid) = .next u es) : u.external.openFiles = s.external.openFiles := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedule_view P tid fp process
  rw [step] at post
  exact congrArg Prod.fst post

end ProvableZdr.Gate.Proof.Timerfd
