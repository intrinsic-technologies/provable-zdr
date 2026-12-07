import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Engine
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs Files KernelFrame

/-- When global init is present, any accepted fatal delivery leaves a different group
to run. The joint kernel stages the exit and appends no event to the supplied log. -/
theorem fatalEvents {s u : KernelState} {pid status es out}
    (ready : DeliveryReady s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    out = es := by
  obtain ⟨g,group,child,_⟩ := fatal_group ready ran
  obtain ⟨_,found,identity⟩ := Option.map_eq_some_iff.mp ready.init
  rw [fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  rw [fatal_with_peer _ _ group (Procs.fatal_has_peer found identity child)
    (by simp [ProcessId.requireNotGlobalInit,child])] at ran
  simpa using (Step.Result.next.inj ran).2.symm

private theorem finishEvents {s u : KernelState} {es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es intr = .next u out) :
    out = es := by
  rw [finish_signal_eq] at ran
  cases intr with
  | none => cases ran; rfl
  | some pair => obtain ⟨_,_⟩ := pair; cases ran; rfl

private theorem scanEvents {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) : out = es := by
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finishEvents ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finishEvents ran
    rename_i task isTask
    split at ran <;> try exact finishEvents ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := dequeueSignal s.external t task info
    have next := (dequeue_signal_frame (info := info) ready isTask).2
    split at ran
    · exact ih next ran
    · rename_i notIgnored
      have default : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with dfl | ign
        · exact dfl
        · simp [Signal.Action.ignores,ign] at notIgnored
      simp only [default,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran
      · exact ih next ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact fatalEvents (s := {s with external := k}) next ran

/-- Dropped signals, accepted fatal delivery, and the return-to-user refresh keep the event log. -/
theorem deliveryEvents {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) : out = es := by
  unfold Engine.deliverSignals at ran
  have finish (res : Step.Result) (run : Rseq.onUserReturn t res = .next u out)
      (pre : ∀ v events, res = .next v events → events = es) : out = es := by
    cases res with
    | next v events =>
      obtain rfl := pre v events rfl
      simp only [Rseq.onUserReturn] at run
      cases refresh : Rseq.refreshIfNotified v.external t with
      | ok k => rw [refresh] at run; exact (Step.Result.next.inj run).2.symm
      | error stop => rw [refresh] at run; cases stop <;> contradiction
    | _ => cases run
  apply finish _ ran
  intro v events body
  split at body
  · split at body
    · exact scanEvents _ ready body
    · exact finishEvents body
  · exact finishEvents body

private def Silent : Step.Result → Prop
  | .next _ events => events = []
  | _ => True

private theorem killSilent {s : KernelState} {tid pid status} (ready : DeliveryReady s.external) :
    Silent (match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    have same := fatalEvents ready ran
    dsimp only
    split <;> exact same
  | _ => trivial

private theorem deliverSilent {s : KernelState} {p tid intr} (ready : DeliveryReady s.external) :
    Silent (Engine.deliverSignals p s tid [] intr) := by
  cases ran : Engine.deliverSignals p s tid [] intr with
  | next u es => exact deliveryEvents ready ran
  | _ => trivial

private theorem readyTask {k : KernelData} {tid t} (ready : DeliveryReady k)
    (found : k.task? tid = some t) (task : Task) (group : task.process = t.process) :
    DeliveryReady (k.setTask tid task) := by
  refine ⟨ready.root,?_,ready.actions⟩
  rw [task?_setTask]
  split
  · subst tid
    have old := ready.init
    rw [found] at old
    exact (congrArg some group).trans old
  · exact ready.init

private theorem scheduleSilent (s : KernelState) (p : Machine.Platform) (t : Tid) (ready : DeliveryReady s.external) :
    Silent (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have target : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | rfl | trivial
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
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals p {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (old : DeliveryReady k)
          (phase : (k.task? t).map Task.process = some ref.task.process) (i j) : Silent (finish k i j) := by
        have select : DeliveryReady {k with current := some t} := ⟨old.root,old.init,old.actions⟩
        unfold finish
        simp only [Id.run]
        split
        · rfl
        · split
          · exact killSilent (s := {s with external := {k with current := some t}}) select
          · cases i with
            | none => rfl
            | some c =>
              obtain ⟨prev,hit,same⟩ := Option.map_eq_some_iff.mp phase
              apply deliverSilent
              exact readyTask select hit _ same.symm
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
            kernel := kernel.setTask current {Rseq.scheduleRefresh task with phase := .parked outgoing}
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) : Silent (outgoing i j) := by
        have initial : (s.external.task? t).map Task.process = some ref.task.process := by rw [target]; rfl
        have parked {id task} (hit : s.external.task? id = some task) :
            Silent (finish (s.external.setTask id {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) i j) := by
          refine tail _ (readyTask ready hit {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)} rfl) ?_ i j
          rw [task?_setTask]
          split
          · subst id; cases Option.some.inj (hit.symm.trans target); rfl
          · exact initial
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ ready initial i j | exact parked (by assumption) | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext,ite_true] <;> first | trivial | exact out none none)

/-- Scheduling a task in this two-process machine emits no event, even on a fatal delivery. -/
theorem scheduleEvents {s u t es} (mi : MachineInv s) (actual : Engine.step P s (.schedule t) = .next u es) :
    es = [] := by
  simp only [Engine.step] at actual
  split at actual <;> try contradiction
  have silent := scheduleSilent s P t (DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  rwa [actual] at silent

/-- The scheduling frame also retains the NSM request log on the accepted joint edge. -/
theorem scheduleFrame {s u t es} (mi : MachineInv s) (actual : Engine.step P s (.schedule t) = .next u es) :
    ChildFrame ⟨s, .schedule t, u, es⟩ := by
  have frame : KernelFrame.Schedule s.external u.external := KernelFrame.accepted mi actual
  have log := congrArg (fun k : KernelData => k.drivers.nsmRequests) frame.stored.fields
  exact .other (by change es.filterMap installed.vsock.output = []; rw [scheduleEvents mi actual]; rfl) log

/-- The joint completion carries the handler's actual events through its signal and
rseq return. Restored signal frames are excluded by the accepted kernel frame. -/
theorem completionEvents {p : Machine.Platform} {s u : KernelState} {tid es} {r : Syscalls.Result}
    (ready : DeliveryReady r.kernel) (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (actual : Engine.completeSyscall p s tid r = .next u es) : es = r.events := by
  cases outcome : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall,outcome,Rseq.guardTransition] at actual
    split at actual <;> try contradiction
    split at actual
    · exact absurd actual ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases pending : r.kernel.pendingSyscall? tid with
    | none => simp [pending] at actual
    | some call =>
      simp only [pending] at actual
      apply deliveryEvents _ actual
      exact readyTask ready (Option.get_mem call.present) {call.task with phase := .user} rfl
  | executes ip sp =>
    simp only [Engine.completeSyscall,outcome,Rseq.guardTransition] at actual
    repeat' first | contradiction | exact deliveryEvents ready actual | split at actual
  | restores ctx fp => exact (noRestore ctx fp outcome).elim
  | blocked | exits =>
    simp only [Engine.completeSyscall,outcome,Rseq.guardTransition] at actual
    repeat' first | contradiction | exact (Step.Result.next.inj actual).2.symm | split at actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay
