import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Contracts.CallSetup.ParkedContext
import ProvableZdr.Gate.Contracts.CallSetup.PendingPC
import ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
import ProvableZdr.Gate.Proof.ReplyResult
import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-! # PID 1's program counter while it is the current task

`CurrentKernelPc s`: whenever PID 1 is the current task, it runs user code (`Control.selected`),
or its call is pending and the CPU waits at the kernel's `SYSCALL` entry (`AtSyscallEntry`).
`current_kernel_pc` proves it at every reachable state by history induction.

Its one open supplier is the forward instruction census `Pid1Phase.run_census`. Per decision:
* a PID-1 instruction is an ordinary row (PID 1 stays selected) or a measured `SYSCALL`, after
  which the CPU is at LSTAR (`measured_syscall_kernel_pc`);
* while PID 1's call is pending, every other decision keeps its task and `RIP`
  (`pending_nonreply_frame`, `pending_nonreply_pc`);
* a reply that leaves PID 1 current leaves it in user mode: its own call completes and default
  signal delivery to init keeps its phase (`deliver_pid1_exact`), and any other reply is `Kept`;
* a switch selects PID 1 only from its parked context (`parked_parent_context`), and a switch to
  another task deselects it (`schedule_other_current`);
* a resume and another task's instruction never newly select PID 1 (`Coverage.Kept`), and a resume
  keeps a selected PID 1's live context (`Receive.pid1VisibleKept_closed`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- PID 1's call is pending and the CPU waits at the kernel's `SYSCALL` entry. -/
def AtSyscallEntry (s : KernelState) : Prop :=
  ∃ task entry, s.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
    s.RIP = Machine.syscallEntry

/-- While PID 1 is the current task, it runs user code or waits at the `SYSCALL` entry. -/
def CurrentKernelPc (s : KernelState) : Prop :=
  s.external.current = some pid1 → Control.selected s ∨ AtSyscallEntry s

namespace KernelPc

/-! ## Small helpers (a copy of private helpers elsewhere) -/

private theorem reached_nil {t : KernelState} (r : Reached installed [] t) :
    ∃ b, BootOk installed gateElf b ∧ sBoot installed gateElf b = some t := by
  generalize hg : ([] : List Edge) = g at r
  cases r with
  | boot ok loaded => exact ⟨_, ok, loaded⟩
  | snoc _ _ => simp at hg

private theorem reached_snoc {g : List Edge} {x : Edge} {t : KernelState}
    (r : Reached installed (g ++ [x]) t) :
    Engine.step P x.before x.decision = .next x.after x.events ∧ x.after = t := by
  generalize hg : g ++ [x] = g2 at r
  cases r with
  | boot _ _ => simp at hg
  | snoc _ step =>
    obtain ⟨_, he⟩ := List.append_inj' hg rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    exact ⟨step, rfl⟩

private theorem next_of_guard {guard : Bool} {result : Step.Result} {u events}
    (step : (if guard then .reject else result) = Step.Result.next u events) :
    result = .next u events := by
  cases guard <;> simp_all

theorem selected_of {s : KernelState} {task : Task} (cur : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task) (user : task.phase = .user) : Control.selected s :=
  ⟨cur, by simp [found, user, Task.Phase.isUser]⟩

private theorem selected_user {t : KernelState} (sel : Control.selected t) :
    ∃ task, t.external.task? pid1 = some task ∧ task.phase = .user := by
  obtain ⟨_, any⟩ := sel
  cases found : t.external.task? pid1 with
  | none => simp [found] at any
  | some task =>
    refine ⟨task, rfl, ?_⟩
    simp only [found, Option.any_some] at any
    cases ph : task.phase <;> simp_all [Task.Phase.isUser]

/-- PID 1 is never a starting clone, finishing an `execve`, exiting or interrupted. -/
private theorem pid1_phase {s : KernelState} (mi : MachineInv s) {task : Task}
    (found : s.external.task? pid1 = some task) :
    (∀ c a, task.phase ≠ .starting c a) ∧ task.phase ≠ .exec ∧ (∀ w, task.phase ≠ .exiting w) ∧
      (∀ e c, task.phase ≠ .interrupted e c) := by
  have saved := mi.pid1Ctx.2 task found
  have good := (mi.pid1.settled task found).phase
  refine ⟨fun c a eq => ?_, fun eq => ?_, fun w eq => ?_, fun e c eq => ?_⟩ <;>
    rw [eq] at saved good <;> first | exact saved | exact good

/-- Copy of `Census.scrubContext_network`'s view facts. -/
private theorem network_same {s u : KernelState} {id ev es}
    (step : Engine.step P s (.network id ev) = .next u es) :
    u.external.current = s.external.current ∧ u.external.task? pid1 = s.external.task? pid1 := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  · have h := congrArg (fun z : KernelState => z.external.tasks.get? pid1) view
    simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using h

/-! ## Default signal delivery to PID 1 keeps its phase -/

private theorem phaseExact_setTask_same (k : KernelData) (tid : Tid) {old : Task} (new : Task)
    (found : k.task? tid = some old) (phase : new.phase = old.phase)
    (process : new.process = old.process) :
    Census.Pid1PhaseKeptExact k (k.setTask tid new) := by
  refine ⟨?_, ?_, id⟩
  · rw [task?_setTask]
    split
    · rename_i eq
      subst eq
      simp [found, phase]
    · rfl
  · rw [task?_setTask]
    split
    · rename_i eq
      subst eq
      simp [found, process]
    · rfl

/-- Copy of `Files.fatal_init` (`Files/CreateRun.lean`, private): init's group cannot die. -/
private theorem fatal_init {s u : KernelState} {status es forced out}
    (root : s.external.hostFacts.nestedPidNamespace = .known false) :
    (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s .namespaceInit status es forced ≠
      .next u out := by
  intro ran
  let k := if forced then s.external.clearUnkillable .namespaceInit else s.external
  have same : k.hostFacts = s.external.hostFacts := by
    unfold k KernelData.clearUnkillable
    repeat' first | rfl | split
  have gap := VM.fatal_global_init k .namespaceInit status (by rw [same, root]; rfl)
  rw [Files.fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome k [] (Syscalls.Exit.fatal .namespaceInit status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  rw [gap] at ran
  contradiction

/-- Signal delivery to PID 1 with default dispositions keeps PID 1's phase and process, and does
not newly select it. Init's group cannot take a fatal default action. The walk follows
`Census.phaseExact_deliverSignals`, which covers the other tasks. -/
theorem deliver_pid1_exact {s u : KernelState} {es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals P s pid1 es intr growth = .next u out) :
    Census.Pid1PhaseKeptExact s.external u.external := by
  have fin {a b : KernelState} {e1 e2 i1}
      (h : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) a e1 i1 = .next b e2) :
      Census.Pid1PhaseKeptExact a.external b.external := by
    rw [Files.finish_signal_eq] at h
    cases i1 with
    | none => cases h; exact Census.phaseExact_refl _
    | some p => cases p; cases h; exact Census.phaseExact_refl _
  have finWake {a b : KernelState} {e1 e2 i1}
      (h : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
        {a with external := if (a.external.task? pid1).any (·.sharedSignalWake) then
          a.external.modifyTask pid1 fun task => {task with sharedSignalWake := false} else a.external}
        e1 i1 = .next b e2) : Census.Pid1PhaseKeptExact a.external b.external := by
    have hfin := fin h
    dsimp only at hfin
    split at hfin
    · exact Census.phaseExact_trans
        (Census.phaseExact_modifyTask_samePhase a.external pid1
          (fun task => {task with sharedSignalWake := false}) (fun _ => rfl) (fun _ => rfl)) hfin
    · exact hfin
  have userRet {a b : KernelState} {e1 e2}
      (h : Rseq.onUserReturn pid1 (.next a e1) = .next b e2) :
      Census.Pid1PhaseKeptExact a.external b.external := by
    simp only [Rseq.onUserReturn] at h
    cases r : Rseq.refreshIfNotified a.external pid1 with
    | error stop => rw [r] at h; cases stop <;> contradiction
    | ok k =>
      rw [r] at h; cases h
      unfold Rseq.refreshIfNotified at r
      split at r
      · exact Files.refresh_relation Census.Pid1PhaseKeptExact Census.phaseExact_refl
          (fun h1 h2 => Census.phaseExact_trans h1 h2) Census.phaseExact_copyToUser
          (fun _ _ => Census.phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
          (fun _ _ => Census.phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl)) r
      · cases r; exact Census.phaseExact_refl _
  have upTo (fuel : Nat) : ∀ {a b : KernelState} {e1 e2},
      Files.DeliveryReady a.external →
      Engine.deliverSignalsUpTo P fuel a pid1 e1 intr growth = .next b e2 →
      Census.Pid1PhaseKeptExact a.external b.external := by
    induction fuel with
    | zero =>
      intro a b e1 e2 _ h
      rw [Engine.deliverSignalsUpTo] at h
      exact finWake h
    | succ fuel ih =>
      intro a b e1 e2 rdy h
      rw [Engine.deliverSignalsUpTo] at h
      dsimp only at h
      split at h <;> try exact finWake h
      rename_i task isTask
      split at h <;> try exact finWake h
      rename_i info _
      split at h <;> try contradiction
      rename_i proc isProc
      let k := Files.dequeueSignal a.external pid1 task info
      obtain ⟨_, nextRdy⟩ := Files.dequeue_signal_frame (info := info) rdy isTask
      have prior : Census.Pid1PhaseKeptExact a.external k := by
        unfold k Files.dequeueSignal
        split
        · exact Census.phaseExact_trans (phaseExact_setTask_same _ _
              {task with pendingSignals := task.pendingSignals.erase info} isTask rfl rfl)
            (Census.phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
        · exact Census.phaseExact_trans (Census.phaseExact_modifyProcess _ _ _)
            (Census.phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
      have initTask : task.process = .namespaceInit := by
        have h0 := rdy.init
        rw [isTask] at h0
        exact Option.some.inj h0
      split at h
      · exact Census.phaseExact_trans prior (ih nextRdy h)
      · rename_i notIgn
        have isDef : (proc.action info.number).handler = Signal.SIG_DFL := by
          rcases rdy.actions _ _ isProc _ with d | ig
          · exact d
          · simp [Signal.Action.ignores, ig] at notIgn
        simp only [isDef, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
        change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
          Step.Result.next b e2 at h
        by_cases prot : (k.unkillable task.process && !Signal.unblockable info.number) = true
        · rw [ite_eq_left prot] at h
          exact Census.phaseExact_trans prior (ih nextRdy h)
        · rw [ite_eq_right prot] at h
          cases act : Signal.defaultAction info.number <;> rw [act] at h <;> try contradiction
          have key : ∀ {pid status es forced}, pid = ProcessId.namespaceInit →
              (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {a with external := k}
                pid status es forced ≠ .next b e2 := by
            intro pid status es forced eq
            subst eq
            exact fatal_init nextRdy.root
          exact (key initTask h).elim
  have withRefresh {r : Step.Result}
      (ran' : Rseq.onUserReturn pid1 r = .next u out)
      (each : ∀ v emitted, r = .next v emitted → Census.Pid1PhaseKeptExact s.external v.external) :
      Census.Pid1PhaseKeptExact s.external u.external := by
    cases r with
    | next v emitted => exact Census.phaseExact_trans (each v emitted rfl) (userRet ran')
    | _ => simp [Rseq.onUserReturn] at ran'
  unfold Engine.deliverSignals at ran
  apply withRefresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch
    · exact upTo _ ready dispatch
    · exact fin dispatch
  · exact fin dispatch

/-! ## Replies -/

/-- Copy of `Coverage.resumed_ready` (`Coverage/ReplyWalk.lean`, private). -/
private theorem resumed_ready {s : KernelState} {r : Syscalls.Result} {t : Tid}
    (ready : Files.DeliveryReady r.kernel) (c : KernelData.PendingSyscall r.kernel t)
    (context : Machine.ThreadContext) :
    Files.DeliveryReady (Engine.resumeSyscall {s with external := r.kernel} c context).external := by
  refine ⟨ready.root, ?_, ready.actions⟩
  change ((r.kernel.setTask t {c.task with phase := .user}).task? pid1).map _ = _
  rw [task?_setTask]
  split
  · subst t
    have old := ready.init
    rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
    exact old
  · exact ready.init

/-- The completion of PID 1's call leaves PID 1 in user mode, or deselects it. -/
private theorem complete_selected {s u : KernelState} {r : Syscalls.Result} {es}
    (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ context fp, r.outcome ≠ .restores context fp)
    (noExec : ∀ entry stack, r.outcome ≠ .executes entry stack)
    (ran : Engine.completeSyscall P s pid1 r = .next u es) (after : u.external.current = some pid1) :
    Control.selected u := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    -- `completeSyscall`: a returned restart code is one of two gaps.
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? pid1 with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      have ex := deliver_pid1_exact (resumed_ready ready c _) ran
      have found : (Engine.resumeSyscall {s with external := r.kernel} c
          (Engine.returnFromSyscall c.entry value)).external.task? pid1 =
          some {c.task with phase := .user} := by
        simp [Engine.resumeSyscall, task?_setTask]
      have phase : (u.external.task? pid1).map Task.phase = some .user := by
        rw [ex.1, found]
        rfl
      obtain ⟨t, ft, pt⟩ := Option.map_eq_some_iff.mp phase
      exact selected_of after ft pt
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran
      exact (Option.some_ne_none pid1 after.symm).elim
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      exact (Option.some_ne_none pid1 after.symm).elim
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i guard
    cases ran
    have current : r.kernel.current = some pid1 := after
    simp [current] at guard
  | executes entry stack => exact (noExec entry stack out).elim
  | restores context fp => exact (noRestore context fp out).elim

/-- An accepted reply that leaves PID 1 the current task leaves it in user mode. -/
theorem reply_current {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (after : u.external.current = some pid1) :
    Control.selected u := by
  have notNew {t : Tid} (curr : s.external.current = some t) (other : t ≠ pid1)
      (kept : Coverage.Kept s.external u.external) : False :=
    other (Option.some.inj (curr.symm.trans (kept.selected after)))
  rcases Coverage.reply_cases mi.seccomp step with ⟨idle, next, got, rfl⟩ | ⟨t, curr, branch⟩
  · have chosen := (Coverage.Kept.notify got).selected after
    rw [idle] at chosen
    cases chosen
  · rcases branch with ⟨call, r, pending, ran, done⟩ | ⟨task, work, r, found, phase, ran, done⟩ |
      ⟨task, r, found, phase, ran, done⟩ | ⟨task, context, address, result, found, phase, ran, done⟩
    · obtain ⟨⟨kept, ready, noRestore⟩, noExec⟩ := Pid1Phase.handler_kept inv mi pending ran
      by_cases self : t = pid1
      · subst self
        exact complete_selected ready noRestore (noExec rfl) done after
      · exact (notNew curr self (kept.trans (Coverage.Kept.complete ready noRestore done))).elim
    · by_cases self : t = pid1
      · subst self
        exact ((pid1_phase mi found).2.2.1 work phase).elim
      · obtain ⟨⟨kept, ready, noRestore⟩, _⟩ := Pid1Phase.exit_kept inv mi curr found phase ran
        exact (notNew curr self (kept.trans (Coverage.Kept.complete ready noRestore done))).elim
    · by_cases self : t = pid1
      · subst self
        exact ((pid1_phase mi found).2.1 phase).elim
      · obtain ⟨kept, ready, noRestore⟩ := Pid1Phase.exec_kept inv mi curr found phase ran
        exact (notNew curr self (kept.trans (Coverage.Kept.complete ready noRestore done))).elim
    · by_cases self : t = pid1
      · subst self
        exact ((pid1_phase mi found).1 context address phase).elim
      · obtain ⟨kept, ready⟩ := Pid1Phase.start_kept inv mi curr found phase ran
        have started : Files.DeliveryReady
            (result.kernel.modifyTask t fun task => {task with phase := .user}) := by
          refine ⟨ready.root, ?_, ready.actions⟩
          rw [task?_modifyTask]
          split
          · rename_i eq
            exact (self eq).elim
          · exact ready.init
        exact (notNew curr self ((kept.trans (Coverage.Kept.modifyTask _ _ _
          (fun _ => Coverage.PhaseKept.user _))).trans
          (Coverage.Kept.default_delivery started done))).elim

/-! ## Resumes and other tasks' instructions -/

private theorem resume_result {s u es tid answers}
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ r, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r ∧
      u = {s with external := r.kernel} := by
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    have result := step
    simp only [Engine.step] at result
    have body := next_of_guard (next_of_guard (next_of_guard result))
    rw [ran] at body
    cases stop <;> contradiction
  | ok r => exact ⟨r, rfl, (accepted_resume_state ran step).1⟩

/-- An instruction of another task keeps PID 1's saved context and does not select PID 1. The walk
is `Pid1Phase.run_other`'s. -/
private theorem run_other_kept {s u es inputs} (mi : MachineInv s)
    (sc : s.external.current ≠ some pid1)
    (step : Engine.step P s (.run inputs) = .next u es) : Coverage.Kept s.external u.external := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  have process := mi.pid1.pid1Process
  have actions := mi.defaultActions
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      have other : tid ≠ pid1 := fun eq => sc (curr.trans (congrArg some eq))
      cases ran : Attempt.run P s task inputs with
      | completed next =>
        rw [ran] at step; cases step
        exact Coverage.Kept.attempt platform inputs task (.inl ran)
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact (Coverage.Kept.attempt platform inputs task (.inr (.inl ran))).trans
            ⟨Coverage.Pid1Kept.setTask _ tid _ (fun eq => (other eq).elim), id⟩
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          have prior := Coverage.Kept.attempt platform inputs task (.inr (.inr ⟨_, ran⟩))
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes platform inputs task (.inr (.inr ⟨fault, ran⟩))
          apply prior.trans
          apply Coverage.Kept.trapped_default ref (root.trans process.rootNamespace) _ _ step
          · obtain ⟨t, found, group, _, _⟩ := process.task
            apply Option.map_eq_some_iff.mp
            rw [threads, found, Option.map_some, group]
          · intro p present sig
            have before : s.external.process? ref.task.process = some p := by
              simpa only [KernelData.process?, groups] using present
            rcases actions _ _ before sig with default | ignored
            · simp [Engine.forcedHandler, default]
            · simp [Engine.forcedHandler, ignored]
      | reject | gap => rw [ran] at step; contradiction

/-! ## Switches -/

/-- A switch to another task leaves PID 1 deselected. The walk follows `Census.schedule_keeps_scrub`. -/
theorem schedule_other_current {s u es tid} (mi : MachineInv s) (toPid1 : tid ≠ pid1)
    (step : Engine.step P s (.schedule tid) = .next u es) : u.external.current ≠ some pid1 := by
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
      have cur : s.external.current = some tid := by simpa using curTid
      cases ph : refTask.task.phase <;> simp [ph] at step'
      all_goals
        obtain ⟨rfl, _⟩ := step'
        rw [cur]
        exact fun eq => toPid1 (Option.some.inj eq)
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
              .next u es) : u.external.current ≠ some pid1 := by
          have ofExactU (ex : Census.Pid1PhaseKeptExact {k with current := some tid} u.external) :
              u.external.current ≠ some pid1 :=
            ex.2.2 (fun eq => toPid1 (Option.some.inj eq))
          simp only [Id.run] at hf
          split at hf
          · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
            exact ofExactU (Census.phaseExact_refl _)
          · cases hge : (s.external.process? refTask.task.process).bind (·.groupExit) with
            | some status =>
              simp only [hge] at hf
              cases hkp : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                  {s with external := {k with current := some tid}} refTask.task.process status [] false with
              | next next events =>
                simp only [hkp] at hf
                have kpEx := Census.phaseExact_fatal_delivery hRdy.root
                  (Option.map_eq_some_iff.mp hInit) tidProcNe hkp
                split at hf
                · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                  exact ofExactU (Census.phaseExact_trans kpEx
                    ⟨rfl, rfl, fun _ eq => toPid1 (Option.some.inj eq)⟩)
                · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                  exact ofExactU kpEx
              | _ => simp [hkp] at hf
            | none =>
              simp only [hge] at hf
              cases incoming with
              | none =>
                obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                exact ofExactU (Census.phaseExact_refl _)
              | some context =>
                simp only at hf
                have setEx : Census.Pid1PhaseKeptExact {k with current := some tid}
                    (({k with current := some tid} : KernelData).setTask tid
                      {refTask.task with phase := .user}) :=
                  Census.phaseExact_setTask_other _ tid _ toPid1
                have rdySet : Files.DeliveryReady
                    (({k with current := some tid} : KernelData).setTask tid
                      {refTask.task with phase := .user}) := by
                  refine ⟨hRdy.root, ?_, hRdy.actions⟩
                  change Option.map Task.process
                    ((({k with current := some tid} : KernelData).setTask tid
                      {refTask.task with phase := .user}).task? pid1) = some .namespaceInit
                  rw [task?_setTask]; simp only [toPid1, Ne.symm toPid1, ↓reduceIte]; exact hRdy.init
                have opSet : ∀ tk, (({k with current := some tid} : KernelData).setTask tid
                    {refTask.task with phase := .user}).task? tid = some tk →
                    tk.process ≠ .namespaceInit := by
                  intro tk htk
                  rw [task?_setTask] at htk; simp at htk; rw [← htk]; exact tidProcNe
                exact ofExactU (Census.phaseExact_trans setEx
                  (Census.phaseExact_deliverSignals rdySet toPid1 opSet hf))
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
              .next u es) : u.external.current ≠ some pid1 := by
          simp only [Id.run] at hout
          cases hcur : s.external.current with
          | none =>
            simp only [hcur] at hout
            exact finishCase s.external incoming intr (by simp [found, tGroup]) readyS hout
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
                  simp only [cph] at hout
                  split at hout <;> try contradiction
                  split at hout <;> try contradiction
                  split at hout <;> try contradiction
                  let k' := s.external.setTask pid1
                    {Rseq.scheduleRefresh t with phase := .parked (Machine.ThreadContext.capture s)}
                  exact finishCase k' incoming intr
                    (by simp [k', task?_setTask, Rseq.scheduleRefresh, tGroup])
                    ⟨readyS.root, by simp [k', task?_setTask, Rseq.scheduleRefresh, tGroup],
                      readyS.actions⟩ hout
                | starting _ _ | exiting _ | exec =>
                  simp only [cph] at hout
                  exact finishCase s.external incoming intr (by simp [found, tGroup]) readyS hout
                | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                  simp only [cph] at hout; contradiction
              · cases cph : ctask.phase with
                | user =>
                  simp only [cph] at hout
                  split at hout <;> try contradiction
                  split at hout <;> try contradiction
                  split at hout <;> try contradiction
                  let k' := s.external.setTask cid
                    {Rseq.scheduleRefresh ctask with phase := .parked (Machine.ThreadContext.capture s)}
                  exact finishCase k' incoming intr
                    (by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, tGroup])
                    ⟨readyS.root, by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, tGroup],
                      readyS.actions⟩ hout
                | starting _ _ | exiting _ | exec =>
                  simp only [cph] at hout
                  exact finishCase s.external incoming intr (by simp [found, tGroup]) readyS hout
                | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                  simp only [cph] at hout; contradiction
        cases rph : refTask.task.phase with
        | parked pctx => simp only [rph, pure_bind] at step'; exact outgoingCase (some pctx) none step'
        | starting _ _ | exiting _ | exec =>
          simp only [rph, pure_bind] at step'; exact outgoingCase none none step'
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

/-- A switch to PID 1 while another task (or none) is current rejects unless PID 1 is parked. -/
private theorem schedule_in_rejects {s u es} (mi : MachineInv s)
    (sc : s.external.current ≠ some pid1) {t : Task} (found : s.external.task? pid1 = some t)
    (groupLives : (s.external.process? t.process).bind (·.groupExit) = none)
    (ph : t.phase = .user ∨ (∃ e, t.phase = .syscall e) ∨ (∃ x, t.phase = .trapped x) ∨
      ∃ e w, t.phase = .blocked e w)
    (step : Engine.step P s (.schedule pid1) = .next u es) : False := by
  obtain ⟨_, procs⟩ := mi.procs
  have step' := step
  simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ite_false] at step'
  unfold Engine.schedule at step'
  simp only [Id.run] at step'
  cases ref : s.external.taskAt? pid1 with
  | none => simp [ref] at step'
  | some refTask =>
    simp only [ref] at step'
    have same : refTask.task = t := Option.some.inj ((TaskAt.lookup refTask).symm.trans found)
    have rph : refTask.task.phase = t.phase := congrArg Task.phase same
    have rproc : refTask.task.process = t.process := congrArg Task.process same
    by_cases curTid : (s.external.current == some pid1) = true
    · exact sc (by simpa using curTid)
    · rw [ite_eq_right curTid] at step'
      by_cases busy : (refTask.task.phase == .exec &&
          ((s.external.process? refTask.task.process).bind (·.groupExit)).isNone &&
          !s.external.onlyThread pid1 refTask.task.process) = true
      · rw [ite_eq_left busy] at step'; contradiction
      · rw [ite_eq_right busy] at step'
        rcases ph with ph | ⟨e, ph⟩ | ⟨x, ph⟩ | ⟨e, w, ph⟩
        · simp only [rph, ph] at step'; contradiction
        · simp only [rph, ph] at step'; contradiction
        · simp only [rph, ph] at step'; contradiction
        · simp only [rph, ph, rproc, groupLives, Option.isSome_none, Bool.false_eq_true,
            ite_false] at step'
          contradiction

/-- A switch to PID 1 from another task selects PID 1. -/
private theorem schedule_in {h s w u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sc : s.external.current ≠ some pid1) (step : Engine.step P s (.schedule pid1) = .next u es) :
    Control.selected u := by
  obtain ⟨t, found, tGroup, _, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨p, pFound, pLive, _, _⟩ := mi.pid1.pid1Process.group
  have groupLives : (s.external.process? t.process).bind (·.groupExit) = none := by
    rw [tGroup, pFound]; exact pLive
  have excluded := pid1_phase mi found
  cases ph : t.phase with
  | parked c => exact (parked_parent_context inv found ph groupLives step).1
  | starting c a => exact (excluded.1 c a ph).elim
  | exec => exact (excluded.2.1 ph).elim
  | exiting work => exact (excluded.2.2.1 work ph).elim
  | interrupted e c => exact (excluded.2.2.2 e c ph).elim
  | user => exact (schedule_in_rejects mi sc found groupLives (.inl ph) step).elim
  | syscall e => exact (schedule_in_rejects mi sc found groupLives (.inr (.inl ⟨e, ph⟩)) step).elim
  | trapped x =>
    exact (schedule_in_rejects mi sc found groupLives (.inr (.inr (.inl ⟨x, ph⟩))) step).elim
  | blocked e wt =>
    exact (schedule_in_rejects mi sc found groupLives (.inr (.inr (.inr ⟨e, wt, ph⟩))) step).elim

end KernelPc

/-! ## The step and the history induction -/

end ProvableZdr.Gate.Proof
