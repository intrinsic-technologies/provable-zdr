import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1Exact
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Contracts.Attempt.Private

/-!
# Child steps against the hidden parent (`ChildStepHiddenParentFrame`)

`childStepHiddenParentFrame_of` proves `ChildStepHiddenParentFrame` (`Machine/ParentFrame.lean`)
from explicit premises:

* the slot half is the hidden-context mirror of the visible
  `childStepParentFrame_of_isolation`, with the same inputs at the source: `PrefixData`, no KVM
  device (`PrefixAt`), `ParentIsolation` (`ParentIsolationAt`) and the remaining native child
  handlers (`ChildHandlersReadAt`). Where the visible proof reads the shown context, it only
  needs that the acting task is not PID 1, which `ChildDecision` gives;
* the phase half takes PID 1's phase exactly across the child's kernel work (`ChildRowsPhase`,
  an explicit premise covering the child's handler, exit stage and retry). Proved here: the
  completion of a
  child's call (`child_completion_pid1_exact`), the clone start (`Reply.start`:
  the start keeps the task table, then the child turns to user mode and takes its signals), an
  instruction step of another task (`run_other_phase`, after Census's `run_other_keeps_parked`)
  and a switch to another task (`schedule_other_phase`, after Census's `schedule_keeps_scrub`:
  with PID 1's context hidden, PID 1 is never the outgoing user task).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-! ## The premises -/

/-- PID 1's phase is the same after as before. -/
abbrev Pid1PhaseSame (k u : KernelData) : Prop :=
  (u.task? pid1).map Task.phase = (k.task? pid1).map Task.phase

/-- Premise: `PrefixData` and no KVM device at invariant states, two inputs of the visible
`childStepParentFrame_of_isolation`. Supplied through `InvariantExtra.prefixData` (from
`Invariant.sourceFacts`) and `Fields.noKvmDevice_of_history`. -/
def PrefixAt : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → MachineInv s →
    PrefixData s.external ∧ NoKvmDevice s.external

/-- Explicit premise (read-only backing isolation archive): every
backed
mapping of PID 1's space is isolated at invariant states. It is the `isolated` input of the
visible `childStepParentFrame_of_isolation`. Why true: `ParentIsolation.boot`, kept by
`ParentIsolation.fork`, `peer_run`, `schedule`, `network` and the frames of the other
decisions. -/
def ParentIsolationAt : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → MachineInv s →
    KernelFrame.ParentIsolation s.external

/-- Explicit premise (remaining native child handlers): with PID
1's mappings
isolated, a child's `read`, `write`, `open`, `mmap`, `readv`, `writev`, `execve`, `exit_group` or
`prlimit64` keeps every readable byte of PID 1 outside the measured BSS. It is the `handlers`
input of the visible `childStepParentFrame_of_isolation`, at any address. Why true: these
handlers store only into the caller's space and the kernel's tables; PID 1's pages are mapped
nowhere else (`ParentIsolation`). -/
def ChildHandlersReadAt : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → MachineInv s →
    KernelFrame.ParentIsolation s.external →
    ∀ (answers : List Syscalls.Answer) (a : Nat) (b : UInt8), ¬ Pid1BssAddress a →
      Control.gateByte s a = some b → KernelFrame.HandlerReadOn [0,1,2,9,19,20,59,231,302] s answers a b

/-- Explicit premise (PID 1's exact phase across a child's kernel work). Why
true: the only kernel writes of another task's phase are a futex wake (PID 1 never waits on a
futex), the exact-PID wait retirement of `reapProcess` (on a child's exit only by auto-reap,
which needs `SIG_IGN` or `SA_NOCLDWAIT` on PID 1's `SIGCHLD`; PID 1 keeps default actions), the
zap of the exiting group (the child's) and signal wakes (which set `sharedSignalWake`, not the
phase). Receive's `Pid1Keep` census walks the same handlers, with the phase kept only for a
user or parked PID 1. -/
structure ChildRowsPhase : Prop where
  /-- A child's catalog handler. -/
  handler : ∀ {h : List Edge} {s : KernelState} {w : Cursor} {answers : List Syscalls.Answer}
    {t : Tid} {r : Syscalls.Result} {call : KernelData.PendingSyscall s.external t},
    Invariant installed h s w → MachineInv s → t ≠ pid1 → s.external.pendingSyscall? t = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    Pid1PhaseSame s.external r.kernel ∧ Receive.ChildCtx r.kernel
  /-- One exit stage of a child. -/
  exit : ∀ {h : List Edge} {s : KernelState} {w : Cursor} {answers : List Syscalls.Answer}
    {t : Tid} {task : Task} {work : Task.ExitWork} {r : Syscalls.Result},
    Invariant installed h s w → MachineInv s → t ≠ pid1 → s.external.current = some t →
    s.external.task? t = some task → task.phase = .exiting work →
    Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
    Pid1PhaseSame s.external r.kernel ∧ Receive.ChildCtx r.kernel
  /-- The retry of a child's blocked call. -/
  retry : ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {tid : Tid}
    {answers : List Syscalls.Answer} {es : List Event},
    Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    Engine.step P s (.resume tid answers) = .next u es → Pid1PhaseSame s.external u.external

/-! ## The slot half -/

theorem not_selected {s : KernelState} (hidden : Control.scrubContext s = none) :
    ¬ Control.selected s := fun selected => by
  have live := Control.activeContext selected.1 selected.2
  rw [hidden] at live
  cases live

/-- Every byte in the measured BSS survives a child decision with a hidden parent. -/
theorem hidden_bss_byte {h w} {e : Edge} {addr : Nat} (inv : Invariant installed h e.before w)
    (mi : MachineInv e.before) (pk : PrefixData e.before.external)
    (noKvm : NoKvmDevice e.before.external)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (child : ChildDecision e)
    (inBss : Pid1BssAddress addr) : Control.gateByte e.after addr = Control.gateByte e.before addr := by
  rcases e with ⟨s, d, u, es⟩
  change Engine.step P s d = .next u es at step
  cases d with
  | schedule t => exact KernelFrame.schedule_gateByte mi step addr
  | network id ev => exact KernelFrame.network_gateByte step addr
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim
  | run i => exact KernelFrame.peer_run_gateByte inv mi (not_selected hidden) step inBss
  | reply a =>
    obtain ⟨t, cur, other⟩ := child
    have off : s.external.current ≠ some pid1 := fun c => other (Option.some.inj (cur.symm.trans c))
    exact BssStep.gateByte inv mi.peerPages (BssStep.reply_peer pk (ready_of_mi mi) noKvm
      (callerTargets_of_mi mi) off (fun _ call _ _ => nrIn_of_mi mi call)
      (fun _ call _ _ hn => vsock_of_mi mi call hn) (fun _ call _ _ hn => ioctlSite_of_mi mi call hn)
      (peerGroup_of_mi mi) (execveShape_of_mi mi) step) inBss
  | resume t a =>
    exact BssStep.gateByte inv mi.peerPages (BssStep.resume_peer pk (ready_of_mi mi) child step) inBss

/-- `peer_reply_readable` with the selected task other than PID 1 in place of the
shown context. -/
theorem hidden_reply_readable {h s w u answers es a b} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external)
    (step : Engine.step P s (.reply answers) = .next u es) (off : s.external.current ≠ some pid1)
    (read : Control.gateByte s a = some b)
    (readonly : KernelFrame.CleanupSelected s.external → KernelFrame.ReadOnlyIsolatedAt s.external a)
    (handler : KernelFrame.HandlerRead s answers a b) :
    Control.gateByte u a = some b := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran finished =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ call.selected)
    rw [KernelFrame.handler_completion_gateByte mi call pending ran finished a]
    by_cases pureCall : (Engine.syscallNumber call.entry.context).toNat ∈ [8,34,117,119,158,218]
    · exact (KernelFrame.task_handler_gateByte mi call pureCall ran a).trans read
    · apply handler call peer pending _ ran
      exact (show ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers, n ∉ [8,34,117,119,158,218] →
        n ∈ [0,1,2,3,9,10,11,12,16,19,20,33,59,231,302] by decide) _
        (mi.childCalls.pending_number peer call) pureCall
  | @exit tid task work r current found phase ran finished =>
    by_cases cleanup : work.stage = .cleanup
    · exact KernelFrame.exit_cleanup_readable inv mi pk current found phase cleanup ran finished read
        (readonly ⟨tid, task, work, current, found, phase, cleanup⟩)
    · exact (KernelFrame.exit_final_gateByte inv mi pk current found phase cleanup ran finished a).trans
        read
  | start _ found phase => exact (pk.noStarting _ _ _ _ found phase).elim

/-- `peer_resume_readable_byte` with the retried task other than PID 1 in place of
the shown context. -/
theorem hidden_resume_readable_byte {h s w u tid answers es addr b}
    (inv : Invariant installed h s w) (mi : MachineInv s) (pk : PrefixData s.external)
    (step : Engine.step P s (.resume tid answers) = .next u es) (peer : tid ≠ pid1)
    (read : Control.gateByte s addr = some b)
    (readonly : ∀ sp m pb, s.external.space? ⟨0⟩ = some sp → sp.mappingAt? addr = some m →
      m.backing = some pb → m.permissions.write = false → IsolatedPage s.external pb) :
    Control.gateByte u addr = some b := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨avoid, _, holds⟩ := AvoidRel.resume_with_parent_reads (Q := fun _ => True) pk ready
    (fun _ eq => (peer eq).elim) (fun _ _ _ _ _ => Or.inl peer) step
  exact (holds peer).readable inv mi pk.bssValid
    (avoid.bssAll (fun _ => trivial) pk mi.peerPages.2).pid1Space read readonly

/-- The slot half: the hidden-context mirror of `childStepParentFrame_of_isolation`. -/
theorem hidden_slot {h w} {e : Edge} (f : CallFrame) (inv : Invariant installed h e.before w)
    (mi : MachineInv e.before) (pk : PrefixData e.before.external)
    (noKvm : NoKvmDevice e.before.external) (isolated : KernelFrame.ParentIsolation e.before.external)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (child : ChildDecision e)
    (handlers : ∀ ans, e.decision = .reply ans → ∀ j < 8, let a := (f.slot + BitVec.ofNat 64 j).toNat
      ¬ Pid1BssAddress a → ∀ b, Control.gateByte e.before a = some b →
        KernelFrame.HandlerReadOn [0,1,2,9,19,20,59,231,302] e.before ans a b) :
    SlotSaved e.before f → SlotSaved e.after f := by
  refine KernelFrame.peer_slot_of_active_bytes mi step ?_
  rintro (⟨i, run⟩ | ⟨ans, op⟩ | ⟨t, ans, op⟩) j bound <;> dsimp only <;> intro b read
  · have ran := run ▸ step
    exact KernelFrame.peer_run_readable_byte inv mi (not_selected hidden) ran read
      (KernelFrame.ParentIsolation.readonly isolated _)
  · by_cases inside : Pid1BssAddress (f.slot + BitVec.ofNat 64 j).toNat
    · exact (hidden_bss_byte inv mi pk noKvm step hidden child inside).trans read
    · have c := child
      unfold ChildDecision at c
      rw [op] at c
      obtain ⟨t, cur, other⟩ := c
      have off : e.before.external.current ≠ some pid1 :=
        fun now => other (Option.some.inj (cur.symm.trans now))
      exact hidden_reply_readable inv mi pk (op ▸ step) off read
        (fun _ => KernelFrame.ParentIsolation.readonly isolated _)
        (KernelFrame.HandlerRead.of_remaining inv mi read (handlers ans op j bound inside b read))
  · by_cases inside : Pid1BssAddress (f.slot + BitVec.ofNat 64 j).toNat
    · exact (hidden_bss_byte inv mi pk noKvm step hidden child inside).trans read
    · have c := child
      unfold ChildDecision at c
      rw [op] at c
      exact hidden_resume_readable_byte inv mi pk (op ▸ step) c read
        (KernelFrame.ParentIsolation.readonly isolated _)

/-! ## The phase half -/

/-- A reply to a task other than PID 1 keeps PID 1's phase, given the handler and exit-stage rows. -/
theorem reply_phase (rows : ChildRowsPhase) {h s w u answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (off : s.external.current ≠ some pid1) : Pid1PhaseSame s.external u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran finished _ _ _ noRestore =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ call.selected)
    obtain ⟨same, hc⟩ := rows.handler inv mi peer pending ran
    exact (KernelFrame.child_completion_pid1_exact hc peer noRestore finished).trans same
  | @exit tid task work r current found phase ran finished _ _ _ _ _ outcome _ =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ current)
    obtain ⟨same, hc⟩ := rows.exit inv mi peer current found phase ran
    exact (KernelFrame.child_completion_pid1_exact hc peer outcome.1 finished).trans same
  | @start tid task ctx addr r current found phase ran done_ _ _ started tasks _ _ _ _ =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ current)
    have readyR : Files.DeliveryReady r.kernel :=
      started.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    have keep : (r.kernel.modifyTask tid fun t => {t with phase := .user}).task? pid1 =
        r.kernel.task? pid1 := by
      rw [task?_modifyTask]
      simp [peer]
    have ready' : Files.DeliveryReady (r.kernel.modifyTask tid fun t => {t with phase := .user}) :=
      ⟨readyR.root, by rw [keep]; exact readyR.init, readyR.actions⟩
    have otherProc : ∀ tk, (r.kernel.modifyTask tid fun t => {t with phase := .user}).task? tid =
        some tk → tk.process ≠ .namespaceInit := by
      intro tk got
      have was : r.kernel.task? tid = s.external.task? tid := by
        simp only [KernelData.task?, tasks]
      rw [task?_modifyTask] at got
      simp only [ite_true, was, found, Option.map_some, Option.some.injEq] at got
      subst got
      obtain ⟨_, facts⟩ := mi.procs
      change task.process ≠ .namespaceInit
      rw [facts.leaders tid task found]
      intro eq
      exact peer (congrArg ProcessId.leaderTid eq)
    have ex := Census.phaseExact_deliverSignals
      (s := {ctx.installUser s with external := r.kernel.modifyTask tid fun t => {t with phase := .user}})
      ready' peer otherProc done_
    have before : (r.kernel.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
      simp only [KernelData.task?, tasks]
    exact ex.1.trans ((congrArg (Option.map Task.phase) keep).trans before)

open Census (Pid1PhaseKeptExact phaseExact_refl phaseExact_trans phaseExact_setTask_other
  phaseExact_fatal_delivery phaseExact_deliverSignals) in
/-- Census's private `attempt_other_phaseExact` (`Census/IdleScrub.lean`), by its private name. -/
theorem attempt_other_exact (platform : Files.GeneratedPlatformFrame)
    {s u : KernelState} {tid} (other : tid ≠ pid1) (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) :
    s.external.current ≠ some pid1 → Pid1PhaseKeptExact s.external u.external :=
  (privconst% ProvableZdr.Gate.Census.IdleScrub ProvableZdr.Gate.Proof.Census.attempt_other_phaseExact)
    platform other i task ran

open Census (Pid1PhaseKeptExact phaseExact_refl phaseExact_trans phaseExact_setTask_other
  phaseExact_fatal_delivery phaseExact_deliverSignals) in
/-- An instruction step of a task other than PID 1 keeps PID 1's phase exactly: the body of
Census's `run_other_keeps_parked` without its parked premise. -/
theorem run_other_phase {s u es i} (mi : MachineInv s) (notCur : s.external.current ≠ some pid1)
    (step : Engine.step P s (.run i) = .next u es) : Pid1PhaseKeptExact s.external u.external := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  obtain ⟨_, procs⟩ := mi.procs
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    have other : tid ≠ pid1 := fun eq => notCur (curr.trans (congrArg some eq))
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task i with
      | completed next =>
        rw [ran] at step; cases step
        exact attempt_other_exact platform other i task (.inl ran) notCur
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact phaseExact_trans
            (attempt_other_exact platform other i task (.inr (.inl ran)) notCur)
            (phaseExact_setTask_other _ tid _ other)
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          have prior := attempt_other_exact platform other i task (.inr (.inr ⟨fault, ran⟩)) notCur
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes platform i task (.inr (.inr ⟨fault, ran⟩))
          have refProc : ref.task.process ≠ .namespaceInit := by
            have eqPr := threads tid
            rw [Option.get_mem ref.present] at eqPr
            cases orig : s.external.task? tid with
            | none => rw [orig] at eqPr; cases eqPr
            | some origT =>
              rw [orig] at eqPr
              have same := Option.some.inj eqPr
              change ((next.external.task? tid).get ref.present).process ≠ .namespaceInit
              rw [same, procs.leaders tid origT orig]
              intro eqInit
              apply other
              cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eqInit)
          have trapEx : Pid1PhaseKeptExact next.external u.external := by
            unfold Engine.trapped at step
            dsimp only [Id.run, bind, pure] at step
            split at step <;> try contradiction
            rename_i proc present
            split at step <;> try contradiction
            split at step <;> try contradiction
            rename_i sig _
            have forced : Engine.forcedHandler proc ref.task sig = none := by
              have before : s.external.process? ref.task.process = some proc := by
                simpa only [KernelData.process?, groups] using present
              rcases mi.defaultActions _ _ before sig with d | ig
              · simp [Engine.forcedHandler, d]
              · simp [Engine.forcedHandler, ig]
            rw [forced] at step
            obtain ⟨t1, f1, g1, _, _⟩ := mi.pid1.pid1Process.task
            have initNext : ∃ t, next.external.task? pid1 = some t ∧ t.process = .namespaceInit := by
              have eq1 := threads pid1
              simp only [f1, Option.map_some, g1] at eq1
              exact Option.map_eq_some_iff.mp eq1
            exact phaseExact_fatal_delivery (root.trans mi.pid1.pid1Process.rootNamespace)
              initNext refProc step
          exact phaseExact_trans prior trapEx
      | reject | gap => rw [ran] at step; contradiction

open Census (Pid1PhaseKeptExact phaseExact_refl phaseExact_trans phaseExact_setTask_other
  phaseExact_fatal_delivery phaseExact_deliverSignals) in
/-- A switch to a task other than PID 1 while PID 1's context is hidden keeps PID 1's phase:
Census's `schedule_keeps_scrub` (switch to another task) with the parked premise replaced by an
unchanged phase. PID 1 is not the outgoing user task, since its context would then be shown. -/
theorem schedule_other_phase {s u es tid} (mi : MachineInv s) (toPid1 : tid ≠ pid1)
    (hidden : Control.scrubContext s = none)
    (step : Engine.step P s (.schedule tid) = .next u es) : Pid1PhaseSame s.external u.external := by
  obtain ⟨_, procs⟩ := mi.procs
  obtain ⟨t, found, tGroup, _, _⟩ := mi.pid1.pid1Process.task
  have step' := step
  simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ite_false] at step'
  unfold Engine.schedule at step'
  simp only [Id.run] at step'
  cases ref : s.external.taskAt? tid with
  | none => simp [ref] at step'
  | some refTask =>
    simp only [ref] at step'
    by_cases curTid : (s.external.current == some tid) = true
    · rw [ite_eq_left curTid] at step'
      cases ph : refTask.task.phase <;> simp [ph] at step'
      all_goals obtain ⟨rfl, _⟩ := step'; rfl
    · rw [ite_eq_right curTid] at step'
      by_cases busy : (refTask.task.phase == .exec &&
          ((s.external.process? refTask.task.process).bind (·.groupExit)).isNone &&
          !s.external.onlyThread tid refTask.task.process) = true
      · rw [ite_eq_left busy] at step'; contradiction
      · rw [ite_eq_right busy] at step'
        have tidProcNe : refTask.task.process ≠ .namespaceInit := by
          rw [procs.leaders tid refTask.task (TaskAt.lookup refTask)]
          intro eqInit; apply toPid1; cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eqInit)
        have readyS : Files.DeliveryReady s.external :=
          Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
        have finishCase (k : KernelData) (incoming : Option Machine.ThreadContext)
            (intr : Option (BitVec 64 × Syscalls.Errno))
            (hSame : (k.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase)
            (hInit : (k.task? pid1).map Task.process = some .namespaceInit)
            (hRdy : Files.DeliveryReady k)
            (hf : (Id.run do
              let k := {k with current := some tid}
              if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
              if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
                match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                    {s with external := k} refTask.task.process status [] false with
                | .next next events =>
                  if (next.external.task? tid).any (·.exitWork.isSome) then
                    return Step.Result.next {next with external.current := some tid} events
                  return Step.Result.next next events
                | result => return result
              match incoming with
              | none => return Step.Result.next {s with external := k} []
              | some context =>
                let k := k.setTask tid {refTask.task with phase := .user}
                return Engine.deliverSignals P {context.installUser s with external := k} tid [] intr) =
              .next u es) : Pid1PhaseSame s.external u.external := by
          have ofExactU (ex : Pid1PhaseKeptExact {k with current := some tid} u.external) :
              Pid1PhaseSame s.external u.external := ex.1.trans hSame
          simp only [Id.run] at hf
          split at hf
          · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
            exact ofExactU (phaseExact_refl _)
          · cases hge : (s.external.process? refTask.task.process).bind (·.groupExit) with
            | some status =>
              simp only [hge] at hf
              cases hkp : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                  {s with external := {k with current := some tid}} refTask.task.process status [] false with
              | next next events =>
                simp only [hkp] at hf
                have kpEx := phaseExact_fatal_delivery hRdy.root
                  (Option.map_eq_some_iff.mp hInit) tidProcNe hkp
                split at hf
                · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                  exact ofExactU (phaseExact_trans kpEx ⟨rfl, rfl, fun _ eq => toPid1 (Option.some.inj eq)⟩)
                · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                  exact ofExactU kpEx
              | _ => simp [hkp] at hf
            | none =>
              simp only [hge] at hf
              cases incoming with
              | none =>
                obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                exact ofExactU (phaseExact_refl _)
              | some context =>
                simp only at hf
                have setEx : Pid1PhaseKeptExact {k with current := some tid}
                    (({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}) :=
                  phaseExact_setTask_other _ tid _ toPid1
                have rdySet : Files.DeliveryReady
                    (({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}) := by
                  refine ⟨hRdy.root, ?_, hRdy.actions⟩
                  change Option.map Task.process
                    ((({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}).task? pid1) =
                    some .namespaceInit
                  rw [task?_setTask]; simp only [toPid1, Ne.symm toPid1, ↓reduceIte]; exact hRdy.init
                have opSet : ∀ tk, (({k with current := some tid} : KernelData).setTask tid
                    {refTask.task with phase := .user}).task? tid = some tk → tk.process ≠ .namespaceInit := by
                  intro tk htk
                  rw [task?_setTask] at htk; simp at htk; rw [← htk]; exact tidProcNe
                exact ofExactU (phaseExact_trans setEx
                  (phaseExact_deliverSignals rdySet toPid1 opSet hf))
        have outgoingCase (incoming : Option Machine.ThreadContext)
            (intr : Option (BitVec 64 × Syscalls.Errno))
            (hout : (Id.run do
              let mut kernel := s.external
              if let some current := kernel.current then
                let some task := kernel.task? current | return Step.Result.reject
                match task.phase with
                | .user =>
                  let out := Machine.ThreadContext.capture s
                  if out.inShadow then return Step.Result.reject
                  if Machine.debugPending s then return Step.Result.gap (.feature "a pending debug trap")
                  if s.CPL != 3 then return Step.Result.reject
                  kernel := kernel.setTask current {Rseq.scheduleRefresh task with phase := .parked out}
                | .starting _ _ | .exiting _ | .exec => pure ()
                | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ =>
                  return Step.Result.reject
              let k := {kernel with current := some tid}
              if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
              if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
                match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                    {s with external := k} refTask.task.process status [] false with
                | .next next events =>
                  if (next.external.task? tid).any (·.exitWork.isSome) then
                    return Step.Result.next {next with external.current := some tid} events
                  return Step.Result.next next events
                | result => return result
              match incoming with
              | none => return Step.Result.next {s with external := k} []
              | some context =>
                let k := k.setTask tid {refTask.task with phase := .user}
                return Engine.deliverSignals P {context.installUser s with external := k} tid [] intr) =
              .next u es) : Pid1PhaseSame s.external u.external := by
          simp only [Id.run] at hout
          cases hcur : s.external.current with
          | none =>
            simp only [hcur] at hout
            exact finishCase s.external incoming intr rfl (by simp [found, tGroup]) readyS hout
          | some cid =>
            simp only [hcur] at hout
            cases hct : s.external.task? cid with
            | none => simp only [hct] at hout; contradiction
            | some ctask =>
              simp only [hct] at hout
              by_cases cidIs1 : cid = pid1
              · subst cidIs1
                cases Option.some.inj (hct.symm.trans found)
                cases cph : t.phase with
                | user =>
                  simp [Control.scrubContext, found, hcur, cph, guard, bind, Option.bind, pure] at hidden
                | starting _ _ | exiting _ | exec =>
                  simp only [cph] at hout
                  exact finishCase s.external incoming intr rfl (by simp [found, tGroup]) readyS hout
                | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                  simp only [cph] at hout; contradiction
              · cases cph : ctask.phase with
                | user =>
                  simp only [cph] at hout
                  split at hout <;> try contradiction
                  split at hout <;> try contradiction
                  split at hout <;> try contradiction
                  let k' := s.external.setTask cid {Rseq.scheduleRefresh ctask with phase := .parked (Machine.ThreadContext.capture s)}
                  exact finishCase k' incoming intr
                    (by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1])
                    (by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, tGroup])
                    ⟨readyS.root, by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, tGroup], readyS.actions⟩
                    hout
                | starting _ _ | exiting _ | exec =>
                  simp only [cph] at hout
                  exact finishCase s.external incoming intr rfl (by simp [found, tGroup]) readyS hout
                | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                  simp only [cph] at hout; contradiction
        cases rph : refTask.task.phase with
        | parked pctx => simp only [rph, pure_bind] at step'; exact outgoingCase (some pctx) none step'
        | starting _ _ | exiting _ | exec => simp only [rph, pure_bind] at step'; exact outgoingCase none none step'
        | blocked _ _ =>
          simp only [rph] at step'
          by_cases ext : ((s.external.process? refTask.task.process).bind (·.groupExit)).isSome = true
          · simp only [ext, ite_true, pure_bind] at step'
            exact outgoingCase none none step'
          · simp only [ext, ite_false] at step'; contradiction
        | interrupted entry code =>
          simp only [rph, pure_bind] at step'
          exact outgoingCase (some (entry.complete code.result)) (some (entry.context.get .rax, code)) step'
        | user | syscall _ | trapped _ => simp only [rph] at step'; contradiction

/-- The phase half: a child decision while PID 1's context is hidden keeps PID 1's phase. -/
theorem hidden_phase (rows : ChildRowsPhase) {h w} {e : Edge}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (child : ChildDecision e) :
    ∀ t, e.before.external.task? pid1 = some t →
      ∃ t', e.after.external.task? pid1 = some t' ∧ t'.phase = t.phase := by
  have same : Pid1PhaseSame e.before.external e.after.external := by
    rcases e with ⟨s, d, u, es⟩
    change Engine.step P s d = .next u es at step
    cases d with
    | run i =>
      obtain ⟨t, cur, other⟩ := child
      exact (run_other_phase mi (fun now => other (Option.some.inj (cur.symm.trans now))) step).1
    | reply a =>
      obtain ⟨t, cur, other⟩ := child
      exact reply_phase rows inv mi step (fun now => other (Option.some.inj (cur.symm.trans now)))
    | resume t a => exact rows.retry inv mi child step
    | schedule t => exact schedule_other_phase mi child hidden step
    | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from child).elim
  intro t found
  change (e.after.external.task? pid1).map Task.phase = (e.before.external.task? pid1).map Task.phase at same
  rw [found] at same
  obtain ⟨t', hit, phase⟩ := Option.map_eq_some_iff.mp same
  exact ⟨t', hit, phase⟩

/-! ## The frame -/

/-- `ChildStepHiddenParentFrame` from PID 1's exact phase across a child's kernel work and the
inputs of the visible frame at the source. -/
theorem childStepHiddenParentFrame_of (rows : ChildRowsPhase) (prefixAt : PrefixAt)
    (isolation : ParentIsolationAt) (handlers : ChildHandlersReadAt) : ChildStepHiddenParentFrame := by
  intro h w e f inv mi step _outstanding hidden child
  obtain ⟨pk, noKvm⟩ := prefixAt inv mi
  have isolated := isolation inv mi
  exact ⟨hidden_phase rows inv mi step hidden child,
    hidden_slot f inv mi pk noKvm isolated step hidden child
      (fun ans _ _ _ outside b read => handlers inv mi isolated ans _ b outside read)⟩

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
