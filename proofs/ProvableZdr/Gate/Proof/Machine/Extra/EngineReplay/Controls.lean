import LinuxUserProofs.Process.ProfileControls
import LinuxUserProofs.Step.Growth.Restart
import X86Proofs.Step.ReadyToStepCore
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-!
# Host controls at every reached state

`HostControls template j s` compares the processor fields outside a thread context. Every
accepted decision from a state of the machine invariant keeps them, given two facts about
generated code from a processor ready to step: a user-mode instruction keeps them
(`UserStepControls`), and a repaired trap leaves the processor ready to step again
(`TrapRetryCore`). Every run edge starts ready to step (`RunCore`, split by who runs).

Everything else the kernel does to the processor installs a thread context or replaces the kernel
data. Signals take default or ignored actions (`MachineInv.defaultActions`), so no handler frame is
written. No reached reply restores a signal frame (`KernelFrame.reply`), and a trap is a group exit
(`accepted_trap_groupExit`). The boot loader starts with the platform's initial controls, so the
source of every edge has them (`hostControls_source`, a carried fact).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A user-mode generated step from a processor ready to step keeps the loader's controls.
This is `attempt_step_controls` (`UserStepControls`). -/
def UserStepControls : Prop :=
  ∀ (template : Machine.ThreadContext) (tsc : BitVec 64) (present : Bool) (before after : KernelState)
    (bits : List Bool), before.CPL = 3 → X86Proofs.ReadyToStepCore before →
    HostControls template before (Machine.initialState P {}) →
    (letI : X86.Machine.Bindings := attemptBindings P tsc
     X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
      some (.next after)) → HostControls template after before

/-- `TrapRetryUser` from a processor ready to step: a repaired trap leaves the processor ready to
step again once RF is clear, so the instruction's retry runs as from a ready state (`step_clearRF`).
Fault delivery sets RF (`deliver_pf`, `afterPageFault_ready`), so the retry state itself is not
ready (`TrapRetryCore`). -/
def TrapRetryCore : Prop :=
  ∀ (template : Machine.ThreadContext) (tid : Tid) (tsc : BitVec 64) (present : Bool)
    (before after : KernelState) (bits : List Bool) (trap : Trap),
    before.external.current = some tid → (before.external.task? tid).map Task.phase = some .user →
    before.CPL = 3 → X86Proofs.ReadyToStepCore before →
    HostControls template before (Machine.initialState P {}) →
    Machine.refusal (Attempt.fetch before.external) before.RIP = none →
    (letI : X86.Machine.Bindings := attemptBindings P tsc
     X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
      some (.next after)) →
    Attempt.classify tid after = .trap trap after → RepairedTrap after.external tid trap →
    after.CPL = 3 ∧ X86Proofs.ReadyToStepCore (LinuxUserProofs.clearRF after)

/-- PID 1 is ready to step at each of its run edges (`RunCorePid1`). -/
def RunCorePid1 : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → s.external.current = some pid1 →
    Engine.step P s (.run i) = .next u es → X86Proofs.ReadyToStepCore s

/-- A child that has not executed the engine is ready to step at each of its run edges
(`RunCoreChild`). -/
def RunCoreChild : Prop :=
  ∀ {h s w i u es tid}, Invariant installed h s w → SourceFacts h s → s.external.current = some tid →
    tid ≠ pid1 → childExecutable s tid ≠ some 4 → Engine.step P s (.run i) = .next u es →
    X86Proofs.ReadyToStepCore s

/-- The engine is ready to step at each of its run edges (`RunCoreEngine`). -/
def RunCoreEngine : Prop :=
  ∀ {h s w i u es tid}, Invariant installed h s w → SourceFacts h s → s.external.current = some tid →
    tid ≠ pid1 → childExecutable s tid = some 4 → Engine.step P s (.run i) = .next u es →
    X86Proofs.ReadyToStepCore s

/-- Every run edge starts from a processor ready to step. -/
def RunCore : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.run i) = .next u es → X86Proofs.ReadyToStepCore s

/-- A run edge has a current task. -/
theorem run_current {s u : KernelState} {i es} (ran : Engine.step P s (.run i) = .next u es) :
    ∃ tid, s.external.current = some tid := by
  simp only [Engine.step] at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  · rename_i tid current
    exact ⟨tid, current⟩

/-- The three suppliers' facts give readiness at every run edge. -/
theorem runCore (pid1Ready : RunCorePid1) (childReady : RunCoreChild) (engineReady : RunCoreEngine) :
    RunCore := by
  unfold RunCore
  intro h s w i u es inv src ran
  obtain ⟨tid, current⟩ := run_current ran
  by_cases same : tid = pid1
  · subst same
    exact pid1Ready inv src current ran
  by_cases engine : childExecutable s tid = some 4
  · exact engineReady inv src current same engine ran
  · exact childReady inv src current same engine ran

namespace Controls

variable {template : Machine.ThreadContext}

theorem kernel (s : KernelState) (k : KernelData) : HostControls template {s with external := k} s := rfl

theorem userInstall (c : Machine.ThreadContext) (s : KernelState) (k : KernelData) :
    HostControls template {c.installUser s with external := k} s := rfl

theorem installedIp (c : Machine.ThreadContext) (s : KernelState) (ip : BitVec 64) :
    HostControls template {c.install s with Next_IP := ip} s := rfl

theorem trans {a b c : KernelState} (x : HostControls template a b) (y : HostControls template b c) :
    HostControls template a c := Eq.trans x y

/-- Readiness to step reads only the processor. -/
theorem core_external {s : KernelState} (k : KernelData) (r : X86Proofs.ReadyToStepCore s) :
    X86Proofs.ReadyToStepCore {s with external := k} :=
  ⟨r.cs, r.lma, r.cr4, r.debug, r.aet, r.event, r.active, r.sti, r.movss, r.singleStep, r.taskSwitch,
    r.breakpoint, r.busLock, r.tf, r.rf⟩

/-- RF is part of the thread context, so clearing it keeps the controls. -/
theorem rfFree (s : KernelState) : HostControls template (clearRF s) s := rfl

/-- A ready processor already has RF clear. -/
theorem ready_clearRF {s : KernelState} (r : X86Proofs.ReadyToStepCore s) :
    X86Proofs.ReadyToStepCore (clearRF s) := by
  have same := X86Proofs.setRF_zero_run s r.rf
  rw [setRF_run] at same
  rw [(Prod.mk.inj same).2]
  exact r

/-- Under an attempt's bindings, the step from a state whose RF-clear form is ready is the step from
that form (`step_clearRF`). -/
theorem step_clear {s : KernelState} {tsc : BitVec 64} {present : Bool} {bits : List Bool}
    {after : KernelState} (r : X86Proofs.ReadyToStepCore (clearRF s))
    (ran : letI : X86.Machine.Bindings := attemptBindings P tsc
      X86.Machine.step (attemptState s bits) (Attempt.translation present) Attempt.delivery =
        some (.next after)) :
    letI : X86.Machine.Bindings := attemptBindings P tsc
    X86.Machine.step (attemptState (clearRF s) bits) (Attempt.translation present) Attempt.delivery =
      some (.next after) := by
  letI : X86.Machine.Bindings := attemptBindings P tsc
  rw [← ran]
  exact (step_clearRF (translation := Attempt.translation present) (events := Attempt.delivery)
    (attemptState s bits) (readyToStepCore_attemptState r bits)).symm

/-- A fatal exit only replaces the kernel data. -/
theorem fatal {s u : KernelState} {pid status es out forced}
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced = .next u out) :
    HostControls template u s := by
  rw [Files.fatal_delivery_eq] at step
  dsimp only at step
  split at step
  · cases step; rfl
  · rename_i stop _
    cases stop <;> contradiction

theorem finish {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted = .next u out) :
    HostControls template u s := by
  rw [Files.finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; rfl
  | some v =>
    obtain ⟨_, _⟩ := v
    cases ran
    exact installedIp _ _ _

/-- An rseq refresh on the way to user mode only replaces the kernel data. -/
theorem userReturn {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (pre : ∀ {v es}, result = .next v es → HostControls template v s) : HostControls template u s := by
  cases result with
  | next v es =>
    cases refreshed : Rseq.refreshIfNotified v.external tid with
    | error stop =>
      simp only [Rseq.onUserReturn, refreshed] at run
      cases stop <;> contradiction
    | ok k =>
      simp only [Rseq.onUserReturn, refreshed] at run
      cases run
      exact trans (kernel v _) (pre rfl)
  | _ => cases run

theorem ofStop_ne {g : Gap} {stop : Syscalls.Stop} {u : KernelState} {out : List Event} :
    Step.Result.ofStop g stop ≠ .next u out := by
  unfold Step.Result.ofStop
  split <;> nofun

/-- A delivery pass with default or ignored actions drops signals or exits fatally
(the shape of `KernelFrame.signalScan`). -/
theorem deliverUpTo (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ran : Engine.deliverSignalsUpTo P fuel s t es intr growth = .next u out)
    (ready : Files.DeliveryReady s.external) : HostControls template u s := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact trans (finish ran) (kernel _ _)
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran
    · exact trans (finish ran) (kernel _ _)
    rename_i task isTask
    split at ran
    · exact trans (finish ran) (kernel _ _)
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    have next := (Files.dequeue_signal_frame (info := info) ready isTask).2
    have retry (later : Engine.deliverSignalsUpTo P fuel {s with external := k} t es intr growth = .next u out) :
        HostControls template u s :=
      trans (ih later next) (kernel _ _)
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores, ignored] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
        Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact trans (fatal ran) (kernel _ _)

theorem deliverSignals {s u : KernelState} {t es out intr growth}
    (ran : Engine.deliverSignals P s t es intr growth = .next u out)
    (ready : Files.DeliveryReady s.external) : HostControls template u s := by
  unfold Engine.deliverSignals at ran
  apply userReturn ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch
    · exact deliverUpTo _ dispatch ready
    · exact finish dispatch
  · exact finish dispatch

/-- Setting a task that keeps its thread group keeps delivery readiness. -/
theorem ready_setTask {k : KernelData} (ready : Files.DeliveryReady k) {tid : Tid} {task : Task}
    (same : (k.task? tid).map Task.process = some task.process) :
    Files.DeliveryReady (k.setTask tid task) := by
  refine ⟨ready.root, ?_, ready.actions⟩
  rw [task?_setTask]
  split
  · rename_i eq
    subst eq
    exact same.symm.trans ready.init
  · exact ready.init

private theorem phase_user {ph : Task.Phase} (h : ph.isUser = true) : ph = .user := by
  cases ph <;> first | rfl | cases h

/-- A completed call with delivery readiness and no frame restore resumes a context or replaces
the kernel data, then delivers signals. -/
theorem complete {s u : KernelState} {t : Tid} {r : Syscalls.Result} {es}
    (ran : Engine.completeSyscall P s t r = .next u es) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp) : HostControls template u s := by
  obtain ⟨outcome, k, events⟩ := r
  unfold Engine.completeSyscall Rseq.guardTransition at ran
  split at ran
  · dsimp only at ran
    cases outcome with
    | returns value =>
      dsimp only at ran
      split at ran
      · -- `completeSyscall`: a returned restart code is one of two gaps.
        exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
      · cases pend : k.pendingSyscall? t with
        | none => simp [pend] at ran
        | some caller =>
          simp only [pend] at ran
          have resumed : Files.DeliveryReady (k.setTask t {caller.task with phase := .user}) :=
            ready_setTask ready
              (by rw [show k.task? t = some caller.task from Option.get_mem caller.present]; rfl)
          exact trans (deliverSignals ran resumed) rfl
    | executes entry sp =>
      dsimp only at ran
      repeat' first
        | (cases ran; done)
        | exact trans (deliverSignals ran ready) rfl
        | split at ran
    | restores ctx fp => exact absurd rfl (noRestore ctx fp)
    | blocked =>
      dsimp only at ran
      repeat' first | (cases ran; done) | (cases ran; rfl) | split at ran
    | exits =>
      dsimp only at ran
      repeat' first | (cases ran; done) | (cases ran; rfl) | split at ran
  · cases ran

/-- The scheduler's result, as a property of its successor. -/
def SchedPost (template : Machine.ThreadContext) (s : KernelState) : Step.Result → Prop
  | .next u _ => HostControls template u s
  | _ => True

/-- Delivery readiness while the scheduler saves and installs contexts, with each thread kept in
its group. -/
private structure SchedReady (k0 k : KernelData) : Prop where
  ready : Files.DeliveryReady k
  thread : ∀ tid, (k.task? tid).map Task.process = (k0.task? tid).map Task.process

private theorem SchedReady.initial {k : KernelData} (ready : Files.DeliveryReady k) : SchedReady k k :=
  ⟨ready, fun _ => rfl⟩

private theorem SchedReady.current {k0 k : KernelData} (x : SchedReady k0 k) (c : Option Tid) :
    SchedReady k0 {k with current := c} :=
  ⟨⟨x.ready.root, x.ready.init, x.ready.actions⟩, x.thread⟩

private theorem SchedReady.set {k0 k : KernelData} (x : SchedReady k0 k) (tid : Tid) (task : Task)
    (same : (k0.task? tid).map Task.process = some task.process) : SchedReady k0 (k.setTask tid task) := by
  have thread : ∀ t, ((k.setTask tid task).task? t).map Task.process = (k0.task? t).map Task.process := by
    intro t
    rw [task?_setTask]
    split
    · rename_i eq
      subst eq
      exact same.symm
    · exact x.thread t
  exact ⟨⟨x.ready.root, (thread pid1).trans ((x.thread pid1).symm.trans x.ready.init), x.ready.actions⟩,
    thread⟩

private theorem deliverPost {s : KernelState} (c : Machine.ThreadContext) (k : KernelData) (t : Tid) (es intr)
    (ready : Files.DeliveryReady k) :
    SchedPost template s (Engine.deliverSignals P {c.installUser s with external := k} t es intr) := by
  cases run : Engine.deliverSignals P {c.installUser s with external := k} t es intr with
  | next u out => exact trans (deliverSignals run ready) (userInstall _ _ _)
  | _ => trivial

private theorem killPost {s : KernelState} (k : KernelData) {tid pid status} :
    SchedPost template s (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} pid status with
  | next u es =>
    dsimp only
    split
    · exact trans (kernel u _) (trans (fatal ran) (kernel _ _))
    · exact trans (fatal ran) (kernel _ _)
  | _ => trivial

set_option maxHeartbeats 1200000 in
/-- Copy of the shape of `KernelFrame.schedule_post` (private in `KernelFrame/Switch.lean`), for the
processor instead of the kernel data. -/
theorem schedulePost (s : KernelState) (t : Tid) (ready : Files.DeliveryReady s.external) :
    SchedPost template s (Engine.schedule P s t) := by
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
      cases ref.task.phase <;> first | exact (rfl : HostControls template s s) | trivial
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
      have tail (k : KernelData) (kept : SchedReady s.external k) (i j) :
          SchedPost template s (finish k i j) := by
        unfold finish
        simp only [Id.run]
        split
        · exact kernel _ _
        · split
          · exact killPost _
          · cases i with
            | none => exact kernel _ _
            | some c =>
              exact deliverPost c _ t [] j
                ((kept.current (some t)).set t {ref.task with phase := .user} target).ready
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
      have out (i j) : SchedPost template s (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task) :
            SchedReady s.external (s.external.setTask tid
              {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          (SchedReady.initial ready).set tid _ (by rw [found]; rfl)
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ (SchedReady.initial ready) _ _
          | exact tail _ (parked (by assumption)) _ _
          | trivial
          | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

theorem schedule {s u : KernelState} {t es} (ready : Files.DeliveryReady s.external)
    (ran : Engine.step P s (.schedule t) = .next u es) : HostControls template u s := by
  simp only [Engine.step] at ran
  split at ran
  · cases ran
  · have post := schedulePost (template := template) s t ready
    rw [ran] at post
    exact post

/-- The attempt's successor, when it has one. -/
def attempted : Attempt.Result → Option KernelState
  | .completed s | .syscall s | .trap _ s => some s
  | .gap _ | .reject => none

private theorem classified {s u : KernelState} {tid}
    (found : attempted (Attempt.classify tid s) = some u) : s = u := by
  unfold Attempt.classify at found
  repeat' first | exact Option.some.inj found | contradiction | split at found

private theorem classify_trap {s u : KernelState} {tid trap}
    (found : Attempt.classify tid s = .trap trap u) : s = u :=
  classified (show attempted (Attempt.classify tid s) = some u by rw [found]; rfl)

private theorem repaired_rows {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) :
    u.current = k.current ∧ (u.task? tid).map Task.phase = some .user := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, task, found, _, _, _, _, after, copy, rfl⟩ := ran
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
  refine ⟨rfl, ?_⟩
  rw [task?_modifyTask, if_pos rfl]
  change ((k.task? tid).map _).map _ = _
  rw [found]
  rfl

private theorem grown_rows {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) :
    u.current = k.current ∧ (u.task? tid).map Task.phase = some .user := by
  obtain ⟨_, _, task, start, count, perm, kind, found, _, rfl⟩ := growStack?_eq_some ran
  have tasks : (StackGrowth.grow k task.space start count perm kind).tasks = k.tasks := by
    unfold StackGrowth.grow; split <;> rfl
  have current : (StackGrowth.grow k task.space start count perm kind).current = k.current := by
    unfold StackGrowth.grow; split <;> rfl
  refine ⟨current, ?_⟩
  rw [task?_modifyTask, if_pos rfl]
  simp only [KernelData.task?, tasks] at found ⊢
  rw [found]
  rfl

/-- Every run of one attempt from a processor ready to step once RF is clear, the copy and stack
retries included, keeps the controls. A retry starts with RF set by the fault's delivery. -/
theorem restarting (user : UserStepControls) (retry : TrapRetryCore) {tid : Tid} {tsc : BitVec 64}
    {present : Bool} : ∀ (fuel : Nat) (fail : Option Nat) (bits : List Bool) (s u : KernelState),
    s.CPL = 3 → X86Proofs.ReadyToStepCore (clearRF s) → HostControls template s (Machine.initialState P {}) →
    s.external.current = some tid → (s.external.task? tid).map Task.phase = some .user →
    attempted (Attempt.runRestarting P tid tsc present fail (fun _ _ => {}) fuel bits s) = some u →
    HostControls template u s
  | 0, _, _, _, _, _, _, _, _, _, found => by simp [Attempt.runRestarting, attempted] at found
  | fuel + 1, fail, bits, s, u, cpl, ready, boot, current, phase, found => by
    rw [Attempt.runRestarting] at found
    split at found
    · simp [attempted] at found
    rename_i notRefused
    have refusal : Machine.refusal (Attempt.fetch s.external) s.RIP = none := by
      cases r : Machine.refusal (Attempt.fetch s.external) s.RIP with
      | none => rfl
      | some reason => exact (notRefused reason r).elim
    split at found
    all_goals try (simp [attempted] at found; done)
    rename_i after raw
    have executed := step_clear ready raw
    have boot' : HostControls template (clearRF s) (Machine.initialState P {}) := trans (rfFree s) boot
    have first : HostControls template after s :=
      trans (user template tsc present (clearRF s) after bits cpl ready boot' executed) (rfFree s)
    generalize hk : Attempt.classify tid after = res at found
    cases res with
    | trap trap stopped =>
      have same : after = stopped := classify_trap hk
      subst same
      dsimp only at found
      have selected : after.external.current = some tid := by
        unfold Attempt.classify at hk
        split at hk
        · cases hk
        · rename_i same
          simpa using same
      have restart {repaired : KernelData} {fail' : Option Nat} (fixed : RepairedTrap after.external tid trap)
          (rows : repaired.current = after.external.current ∧ (repaired.task? tid).map Task.phase = some .user)
          (next : attempted (Attempt.runRestarting P tid tsc present fail' (fun _ _ => {}) fuel
            (bits.drop after.oracle.position) {after with external := repaired}) = some u) :
          HostControls template u s := by
        obtain ⟨cpl', ready'⟩ :=
          retry template tid tsc present (clearRF s) after bits trap current phase cpl ready boot' refusal executed
            hk fixed
        have later := restarting user retry fuel fail' (bits.drop after.oracle.position)
          {after with external := repaired} u cpl' (core_external (s := clearRF after) repaired ready')
          (trans (kernel after repaired) (trans first boot)) (rows.1.trans selected) rows.2 next
        exact trans later (trans (kernel after repaired) first)
      cases fixed : Attempt.repairWrite? after.external tid trap with
      | some repaired =>
        simp only [fixed] at found
        exact restart (Or.inl (by rw [fixed]; rfl)) (repaired_rows fixed) found
      | none =>
        simp only [fixed] at found
        cases grown : Attempt.growStack? after.external tid trap (fail == some 0) with
        | some repaired =>
          simp only [grown] at found
          exact restart (Or.inr ⟨fixed, fail == some 0, by rw [grown]; rfl⟩) (grown_rows grown) found
        | none =>
          simp only [grown] at found
          obtain rfl : after = u := Option.some.inj found
          exact first
    | completed v =>
      have same : after = v := classified (show attempted (Attempt.classify tid after) = some v by rw [hk]; rfl)
      subst same
      obtain rfl : after = u := Option.some.inj found
      exact first
    | syscall v =>
      have same : after = v := classified (show attempted (Attempt.classify tid after) = some v by rw [hk]; rfl)
      subst same
      obtain rfl : after = u := Option.some.inj found
      exact first
    | gap g => exact absurd found (by simp [attempted])
    | reject => exact absurd found (by simp [attempted])

/-- An accepted instruction attempt from a processor ready to step keeps the controls. -/
theorem attempt (user : UserStepControls) (retry : TrapRetryCore) {s u : KernelState} {tid : Tid}
    (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (ready : X86Proofs.ReadyToStepCore s) (boot : HostControls template s (Machine.initialState P {}))
    (found : attempted (Attempt.run P s task i) = some u) : HostControls template u s := by
  unfold Attempt.run at found
  split at found
  · exact absurd found (by simp [attempted])
  · rename_i cpl
    have phase : (s.external.task? tid).map Task.phase = some .user := by
      rw [show s.external.task? tid = some task.task from Option.get_mem task.present]
      exact congrArg some (phase_user task.user)
    exact restarting user retry _ _ _ s u (by simpa using cpl) (ready_clearRF ready) boot task.selected phase
      found

theorem run (user : UserStepControls) (retry : TrapRetryCore) {s u : KernelState} {i es}
    (mi : MachineInv s) (ready : X86Proofs.ReadyToStepCore s)
    (boot : HostControls template s (Machine.initialState P {}))
    (ran : Engine.step P s (.run i) = .next u es) : HostControls template u s := by
  simp only [Engine.step] at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  rename_i tid current
  split at ran
  · cases ran
  rename_i task found
  have tried {x : KernelState} {r : Attempt.Result} (eq : Attempt.run P s task i = r)
      (some_ : attempted r = some x) : HostControls template x s :=
    attempt user retry i task ready boot (by rw [eq]; exact some_)
  split at ran
  · cases ran
  · rename_i after done_
    cases ran
    exact tried done_ rfl
  · rename_i after done_
    split at ran
    · cases ran
    · cases ran
      exact trans (kernel _ _) (tried done_ rfl)
  · rename_i trap after done_
    split at ran
    · cases ran
    · rename_i caller _
      obtain ⟨_, _, _, _, rfl⟩ := accepted_trap_groupExit mi task done_ caller ran
      exact trans (kernel _ _) (tried done_ rfl)
  · cases ran

/-- The else branch of a rejected test. -/
private theorem ite_next {c : Prop} [Decidable c] {a b : Step.Result} {u : KernelState} {es : List Event}
    (ran : ite c a b = .next u es) (ne : a ≠ .next u es) : b = .next u es := by
  by_cases hc : c
  · rw [if_pos hc] at ran; exact absurd ran ne
  · rwa [if_neg hc] at ran

private theorem reject_ne {u : KernelState} {es : List Event} : Step.Result.reject ≠ .next u es :=
  fun same => Step.Result.noConfusion same

/-- Every accepted decision from a state of the machine invariant keeps the controls, given
readiness at a run edge. -/
theorem step (user : UserStepControls) (retry : TrapRetryCore) {s u : KernelState} {d es}
    (mi : MachineInv s) (boot : HostControls template s (Machine.initialState P {}))
    (core : ∀ {i u es}, Engine.step P s (.run i) = .next u es → X86Proofs.ReadyToStepCore s)
    (ran : Engine.step P s d = .next u es) : HostControls template u s := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  cases d with
  | run i => exact run user retry mi (core ran) boot ran
  | schedule t => exact schedule ready ran
  | reply answers =>
    cases KernelFrame.reply mi ran with
    | syscall call r pending _ done_ _ _ readyR noRestore => exact complete done_ readyR noRestore
    | exit r current found phase _ done_ stage _ _ _ _ outcome =>
      exact complete done_ (stage.ready ready) outcome.1
    | @start tid task ctx addr r current found phase _ done_ _ _ started =>
      exact trans (deliverSignals done_ ((started.started tid).2 ready)) (userInstall _ _ _)
  | _ =>
    simp only [Engine.step] at ran
    repeat' first
      | (cases ran; done)
      | (cases ran; exact kernel s _)
      | (cases ran; rfl)
      | exact absurd ran ofStop_ne
      | (replace ran := ite_next ran reject_ne)
      | (unfold Rseq.guardTransition at ran)
      | split at ran

private theorem loader_controls {p exe argv envp cfg boot choice s} (template : Machine.ThreadContext)
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    HostControls template s (Machine.initialState p {}) := by
  exact hostControls_load (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded)) template

/-- The boot loader starts with the platform's initial controls. -/
theorem boot {b s} (loaded : sBoot installed gateElf b = some s) :
    HostControls template s (Machine.initialState P {}) := by
  unfold sBoot at loaded
  cases image : Loader.readExecutable gateElf with
  | error err => simp [image, Except.toOption] at loaded
  | ok exe =>
    simp only [image, Except.toOption] at loaded
    exact loader_controls template loaded

end Controls

/-- Host controls at the source of every edge, a carried fact: the boot loader's, and each
accepted decision keeps them. -/
theorem hostControls_source (user : UserStepControls) (retry : TrapRetryCore) (core : RunCore)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ template : Machine.ThreadContext, HostControls template s (Machine.initialState P {}) :=
  SourceFacts.carried (X := fun _ s => ∀ template : Machine.ThreadContext, HostControls template s (Machine.initialState P {}))
    (fun _ loaded _ => Controls.boot loaded)
    (fun inv src old ran template =>
      Controls.trans (Controls.step user retry src.machine (old template) (fun run => core inv src run) ran)
        (old template))
    inv src

end ProvableZdr.Gate.Proof.Extra.EngineReplay
