import ProvableZdr.Gate.Contracts.Boot.Replies
import ProvableZdr.Gate.Proof.Machine.Quiet.StepSafe
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Contracts.Boot.PagingReply
/-! Stop classifications. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Extra.KernelStop
open LinuxUser.Syscalls

open LinuxUser.Syscalls.Memory

private theorem pagingChoiceStop {c : Context} {space minAddr stop}
    (raw : (Mmap.Choice.read space minAddr Boot.pagingProbe
      (Mmap.Form.ofAnonymous Boot.pagingProbe)).run c = .error stop) : Boot.QuietStop stop := by
  have fixed : Boot.pagingProbe.replaces = false := rfl
  cases packet : c.answers with
  | nil =>
    have read : readAnswer.run c = .error (.input .missing) := by
      simp only [readAnswer, StateT.run_bind, StateT.run_get, pure_bind, packet]
      rfl
    unfold Mmap.Choice.read at raw
    rw [StateT.run_bind, read] at raw
    cases raw
    constructor
  | cons a rest =>
    have read : readAnswer.run c = .ok (a, {c with answers := rest}) := by
      simp [readAnswer, packet, StateT.run_bind, StateT.run_get, pure_bind]
      rfl
    unfold Mmap.Choice.read at raw
    rw [StateT.run_bind, read] at raw
    dsimp only [bind, Except.bind] at raw
    cases a <;> simp only [fixed, Bool.false_eq_true, ↓reduceDIte] at raw
    all_goals repeat' split at raw
    all_goals cases raw <;> constructor

/-- The measured mmap probe can reject a packet but cannot stop on a model gap. -/
theorem pagingStopped {k raw answers cpu r task space}
    (caller : k.currentTask? = some task) (memory : k.currentSpace? = some space)
    (clean : VM.NoKvm k) (args : Mmap.Arguments.decode raw = Boot.pagingProbe)
    (stopped : Syscalls.execute k 9 raw answers cpu = .error r) : Boot.QuietStop r := by
  let c : Context := ⟨k, answers, [], none, cpu⟩
  have which : catalog.lookup (9 : BitVec 64) = some (Handler.returning
      fun raw => Mmap.execute (Mmap.Arguments.decode raw)) := rfl
  have anonymous : Boot.pagingProbe.hasFlag Mmap.Arguments.MAP_ANONYMOUS = true := by decide
  have supported : Mmap.supported Boot.pagingProbe = true := by decide
  have fixed : Boot.pagingProbe.replaces = false := rfl
  have caller' : c.kernel.currentTask? = some task := caller
  have memory' : c.kernel.currentSpace? = some space := memory
  simp only [Syscalls.execute, which, Handler.returning, args, runOutcome] at stopped
  change ((withDriverReleaseOnReturn (Outcome.returns <$> Mmap.execute Boot.pagingProbe)).run c >>= _) = _ at stopped
  have outer := stopped
  unfold withDriverReleaseOnReturn at stopped
  simp only [StateT.run_bind, StateT.run_map] at stopped
  generalize ran : (Mmap.execute Boot.pagingProbe).run c = result at stopped
  cases result with
  | error stop =>
    change (.error stop : Except Stop Syscalls.Result) = .error r at stopped
    cases stopped
    unfold Mmap.execute at ran
    simp only [getCurrentTask, StateT.run_bind, StateT.run_get, StateT.run_pure, caller',
      pure_bind, fixed, Bool.false_and, Bool.false_eq_true, ite_false, anonymous, Bool.not_true,
      supported, getAddressSpace, memory'] at ran
    cases read : (Mmap.Choice.read space c.kernel.placementFloor Boot.pagingProbe
        (Mmap.Form.ofAnonymous Boot.pagingProbe)).run c with
    | error err =>
      rw [read] at ran
      cases ran
      exact pagingChoiceStop read
    | ok pair =>
      obtain ⟨choice, mid⟩ := pair
      rw [read] at ran
      dsimp only [bind, Except.bind] at ran
      obtain ⟨err, _, effect⟩ := Boot.paging_probe_errno c.kernel task.space space choice
      rw [effect] at ran
      cases ran
  | ok pair =>
    obtain ⟨v, last⟩ := pair
    obtain ⟨_, _, _, same⟩ := Boot.paging_handler_errno ran
    have current' : last.kernel.currentTask? = some task := same ▸ caller'
    have clean' : VM.NoKvm last.kernel := same ▸ clean
    have release : (Driver.releaseUnheld task.space).run last = .ok ((), last) :=
      VM.releaseUnheld_run_of_allKvmReferenced _ _ clean'.allKvmReferenced
    have body : (Outcome.returns <$> Mmap.execute Boot.pagingProbe).run c = .ok (.returns v, last) := by
      rw [StateT.run_map, ran]
      rfl
    have who : getCurrentTask.run last = .ok (task, last) := by
      simp only [getCurrentTask, StateT.run_bind, StateT.run_get, pure_bind, current']
      rfl
    have swept : (withDriverReleaseOnReturn (Outcome.returns <$> Mmap.execute Boot.pagingProbe)).run c =
        .ok (.returns v, last) := by
      unfold withDriverReleaseOnReturn
      rw [StateT.run_bind, body]
      dsimp only [bind, Except.bind]
      change ((do
        let task ← getCurrentTask
        Driver.releaseUnheld task.space
        pure (.returns v)) : SysM Outcome).run last = _
      rw [StateT.run_bind, who]
      dsimp only [bind, Except.bind]
      change ((Driver.releaseUnheld task.space).run last >>= fun pair => .ok (Outcome.returns v, pair.2)) = _
      rw [release]
      rfl
    rw [swept] at outer
    cases rest : last.answers <;> simp [rest, bind, Except.bind, pure, Except.pure] at outer
    cases outer
    exact .input _

/-- Forward progress of a quiet committed exec with a matching caller, even though
an exec outcome is outside `replySafe.Direct`. -/
theorem execCompletion {s tid r entry sp before after}
    (rseq : NoRseq s) (out : r.outcome = Outcome.executes entry sp)
    (caller : s.external.task? tid = some before) (selected : r.kernel.current = some tid)
    (fresh : r.kernel.task? tid = some after) (same : after.process = before.process)
    (user : after.phase = .user) (quiet : after.signalPending = false) (notify : after.rseqNotify = false) :
    Engine.completeSyscall P s tid r =
      .next ((Loader.startThread P entry sp).installUser {s with external := r.kernel}) r.events := by
  have found : r.kernel.currentTask? = some after := by simp [KernelData.currentTask?, selected, fresh]
  let cpu := (Loader.startThread P entry sp).installUser {s with external := r.kernel}
  have row : cpu.external.task? tid = some after := fresh
  have delivery := VM.deliverSignals_quiet (p := P) (s := cpu) (t := tid)
    (by simp [row, quiet]) (by simp [row, notify]) r.events none
  simpa only [Engine.completeSyscall, Rseq.guardTransition, Quiet.areasKept_of_source rseq,
    ite_true, out, selected, found, caller, same, bne_self_eq_false, user,
    Task.Phase.isUser, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false] using delivery

end Extra.KernelStop

/-- The handler selected by a reply, after removing PID 1's terminal pause. -/
def replySafe.HandlerResult (s : KernelState) (tid : Tid) (answers : List Syscalls.Answer)
    (raw : Except Syscalls.Stop Syscalls.Result) : Prop :=
  (∃ call : KernelData.PendingSyscall s.external tid,
    s.external.pendingSyscall? tid = some call ∧
    (tid = pid1 → Engine.syscallNumber call.entry.context ≠ 34) ∧
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = raw) ∨
  (∃ task work, tid ≠ pid1 ∧ s.external.task? tid = some task ∧ task.phase = .exiting work ∧
    Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = raw)

/-- Outcomes for which the engine's completion checks and return to user mode
can be discharged directly from the handler's result. -/
def replySafe.Direct (tid : Tid) (r : Syscalls.Result) : Prop :=
  match r.outcome with
  | .returns v => Syscalls.Errno.restartCode? v = none ∧
      ∃ c : KernelData.PendingSyscall r.kernel tid, r.kernel.pendingSyscall? tid = some c ∧
        c.task.signalPending = false ∧ c.task.rseqNotify = false
  | .blocked => r.kernel.current = some tid ∧
      (r.kernel.pendingExecs.contains tid = true ∨
        ∃ task entry wait, r.kernel.task? tid = some task ∧ task.phase = .blocked entry wait)
  | .exits => ((r.kernel.task? tid).any (·.exitWork.isNone) || r.kernel.current.isSome) = false
  | _ => False

private theorem replySafe.direct_safe {s tid r} (rseq : NoRseq s) (direct : replySafe.Direct tid r) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  unfold replySafe.Direct at direct
  simp only [Engine.completeSyscall, Rseq.guardTransition, Quiet.areasKept_of_source rseq, ite_true]
  cases out : r.outcome <;> rw [out] at direct
  case returns v =>
    obtain ⟨normal, c, caller, sig, notify⟩ := direct
    simp only [normal, Option.isSome_none, Bool.false_eq_true, ite_false, caller]
    let ret := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry v)
    have row : ret.external.task? tid = some {c.task with phase := .user} := by
      simp [ret, Engine.resumeSyscall, task?_setTask]
    change Quiet.SafeResult (Engine.deliverSignals P ret tid r.events)
    have quiet : ({c.task with phase := .user} : Task).signalPending = false := sig
    rw [VM.deliverSignals_quiet (by simp [row, quiet]) (by simp [row, notify]) _ none]
    trivial
  case blocked =>
    obtain ⟨current, pend | ⟨task, entry, wait, row, phase⟩⟩ := direct
    · simp [current, pend, Quiet.SafeResult]
    · simp only [current, beq_self_eq_true, Bool.and_true]
      split
      · trivial
      · rw [row]
        cases task
        simp_all [Quiet.SafeResult]
  case exits => simp [direct, Quiet.SafeResult]
  all_goals exact direct.elim

/-- A stopped mmap probe with an identified caller and address space. -/
def replySafe.PagingStop (s : KernelState) (answers : List Syscalls.Answer) (stop : Syscalls.Stop) : Prop :=
  ∃ raw task space, s.external.currentTask? = some task ∧ s.external.currentSpace? = some space ∧
    Syscalls.Memory.Mmap.Arguments.decode raw = Boot.pagingProbe ∧
    Syscalls.execute s.external 9 raw answers (Engine.cpuInfo P) = .error stop

/-- An exec that can install its new context and return directly to user mode. -/
def replySafe.QuietExec (s : KernelState) (tid : Tid) (r : Syscalls.Result) : Prop :=
  ∃ entry sp before after, r.outcome = .executes entry sp ∧ s.external.task? tid = some before ∧
    r.kernel.current = some tid ∧ r.kernel.task? tid = some after ∧ after.process = before.process ∧
    after.phase = .user ∧ after.signalPending = false ∧ after.rseqNotify = false

/-- Raw handlers still needing classification after the measured mmap case. -/
def replySafe.Stopped (h : List Edge) (s : KernelState) (tid : Tid) (answers : List Syscalls.Answer) : Prop :=
  ∀ stop, Extra.KernelStop h s → replySafe.HandlerResult s tid answers (.error stop) →
    ¬replySafe.PagingStop s answers stop → Boot.QuietStop stop

/-- Successful outcomes still needing classification after direct completion and quiet exec. -/
def replySafe.Completed (h : List Edge) (s : KernelState) (tid : Tid) (answers : List Syscalls.Answer) : Prop :=
  ∀ r, Extra.KernelStop h s → replySafe.HandlerResult s tid answers (.ok r) → Files.DeliveryReady r.kernel →
    (∀ ctx fp, r.outcome ≠ .restores ctx fp) → ¬replySafe.Direct tid r → ¬replySafe.QuietExec s tid r →
    Quiet.SafeResult (Engine.completeSyscall P s tid r)

private theorem replySafe.handler {h s w tid answers} (inv : Invariant installed h s w)
    (current : s.external.current = some tid)
    (src : SourceFacts h s) (stops : replySafe.Stopped h s tid answers)
    (completes : replySafe.Completed h s tid answers) (raw : Except Syscalls.Stop Syscalls.Result) (tag : Gap)
    : replySafe.HandlerResult s tid answers raw →
    Quiet.SafeResult (match raw with
      | .error stop => Step.Result.ofStop tag stop
      | .ok r => Engine.completeSyscall P s tid r) := by
  intro ran
  cases raw with
  | error stop =>
    suffices ok : Boot.QuietStop stop by cases ok <;> trivial
    by_cases paging : replySafe.PagingStop s answers stop
    · obtain ⟨raw, task, space, caller, memory, args, executed⟩ := paging
      exact Extra.KernelStop.pagingStopped caller memory src.machine.pid1.noKvm args executed
    · exact stops stop src.extra.stop ran paging
  | ok r =>
    change Quiet.SafeResult (Engine.completeSyscall P s tid r)
    have mi := src.machine
    have effect : ReplyEffect s r := by
      rcases ran with ⟨call, pending, _, executed⟩ | ⟨task, work, _, found, phase, advanced⟩
      · exact ChildCases.childReplyHandler inv mi (src.child inv) call pending executed
      · exact ChildCases.childReplyExit inv mi current found phase advanced
    by_cases clean : replySafe.Direct tid r
    · exact replySafe.direct_safe mi.childCalls.rseq clean
    · by_cases exec : replySafe.QuietExec s tid r
      · obtain ⟨entry, sp, before, after, out, caller, selected, fresh, same, user, quiet, notify⟩ := exec
        rw [Extra.KernelStop.execCompletion mi.childCalls.rseq out caller selected fresh same user quiet notify]
        trivial
      · exact completes r src.extra.stop ran effect.ready effect.kept clean exec

theorem reply_of_source {h s w} (answers : List Syscalls.Answer) (inv : Invariant installed h s w)
    (src : SourceFacts h s)
    (stops : ∀ tid, s.external.current = some tid → replySafe.Stopped h s tid answers)
    (completes : ∀ tid, s.external.current = some tid → replySafe.Completed h s tid answers) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  have mi := src.machine
  cases current : s.external.current with
  | none =>
    obtain ⟨_, facts⟩ := mi.procs
    simp [Engine.step, current, facts.noNotification, Quiet.SafeResult]
  | some tid =>
    cases pending : s.external.pendingSyscall? tid with
    | some call =>
      have allow : Engine.seccompVerdict s.external call = .allow := by
        simp [Engine.seccompVerdict, mi.seccomp tid call.task (TaskAt.lookup call.toTaskAt)]
      by_cases pause : tid = pid1 ∧ Engine.syscallNumber call.entry.context = 34
      · obtain ⟨rfl, nr⟩ := pause
        cases answers with
        | nil =>
          obtain ⟨u, _, step, _⟩ := Cleanup.pid1_pause_reply inv.endpoint.pid1Quiet pending nr allow []
          rw [step]
          trivial
        | cons a rest =>
          rw [Cleanup.pid1_pause_reply inv.endpoint.pid1Quiet pending nr allow (a :: rest)]
          trivial
      · simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
          ite_false, pending, Engine.replySyscall, allow]
        apply replySafe.handler inv current src (stops tid current) (completes tid current) (Syscalls.execute s.external _ _ answers _) (.syscall _)
        exact .inl ⟨call, pending, fun eq nr => pause ⟨eq, nr⟩, rfl⟩
    | none =>
      simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ite_false, pending]
      cases found : s.external.task? tid with
      | none => trivial
      | some task =>
        have settled (eq : tid = pid1) : GoodPhase task.phase := by
          subst tid
          exact (mi.pid1.settled task found).phase
        simp only [Option.map_some]
        cases phase : task.phase with
        | exec => exact (ChildCases.noExecPhase mi found phase).elim
        | starting ctx address =>
          by_cases init : tid = pid1
          · have good := settled init
            rw [phase] at good
            exact good.elim
          · exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
        | exiting work =>
          let raw := Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P)
          have child : tid ≠ pid1 := by
            intro eq
            have good := settled eq
            rw [phase] at good
            exact good
          have safe := replySafe.handler inv current src (stops tid current) (completes tid current) raw .unsupportedForm
            (.inr ⟨task, work, child, found, phase, rfl⟩)
          dsimp only
          cases executed : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work)
            (Engine.cpuInfo P) <;> simpa only [raw, executed] using safe
        | _ => trivial

end ProvableZdr.Gate.Proof
