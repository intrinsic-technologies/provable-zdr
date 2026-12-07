import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals

/-! # PID 1's phase across a child decision, at one source

`hidden_phase` (`HiddenParentFrame.lean`) takes `ChildRowsPhase`, whose rows quantify over every
invariant state. Their only state input is namespace init's empty signal table
(`childRowsPhase_of_init`), read at the decision's source. `hidden_phase_on` takes that table at
the source, and `hidden_phase_src` reads it from the source's `SourceFacts`
(`InitSig.carried`), so neither reaches `Machine.HistoryInduction`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- `ChildRowsPhase.handler` of `childRowsPhase_of` (with `childIoExitPhase_of`), at one source. -/
theorem handler_phase_on {h s w answers t r} {call : KernelData.PendingSyscall s.external t}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (initEmpty : Sub.MTruncate.Survive.InitActionsEmpty s.external) (child : t ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1PhaseSame s.external r.kernel ∧ Receive.ChildCtx r.kernel := by
  refine ⟨?_, handler_ctx mi call child ran⟩
  have census : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      n ∈ [2,3,8,9,10,11,12,16,33,34,117,119,158,218,302] ∨ n ∈ [0,1,19,20,231] ∨ n = 59 := by
    decide
  rcases census _ (mi.childCalls.pending_number child call) with ordinaryCall | rest | exec
  · exact Sub.KfFields.ParentRaw.ordinary mi call child ordinaryCall ran
  · have split : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20] ∨
        (Engine.syscallNumber call.entry.context).toNat = 231 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at rest ⊢
      omega
    rcases split with rows | exit
    · exact childIoPhase inv mi child rows ran
    · exact exit_group_exact inv mi initEmpty call (BitVec.eq_of_toNat_eq exit) ran
  · exact Sub.KfFields.ParentRaw.execve mi call child (BitVec.eq_of_toNat_eq exec) ran

/-- `reply_phase` at one source. -/
theorem reply_phase_on {h s w u answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (initEmpty : Sub.MTruncate.Survive.InitActionsEmpty s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (off : s.external.current ≠ some pid1) : Pid1PhaseSame s.external u.external := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran finished _ _ _ noRestore =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ call.selected)
    obtain ⟨same, hc⟩ := handler_phase_on inv mi initEmpty peer ran
    exact (KernelFrame.child_completion_pid1_exact hc peer noRestore finished).trans same
  | @exit tid task work r current found phase ran finished _ _ _ _ _ outcome _ =>
    have peer : tid ≠ pid1 := fun eq => off (eq ▸ current)
    obtain ⟨same, hc⟩ := exit_row mi initEmpty peer current found phase ran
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

/-- `hidden_phase` at one source, from init's empty signal table there. -/
theorem hidden_phase_on {h w} {e : Edge}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (initEmpty : Sub.MTruncate.Survive.InitActionsEmpty e.before.external)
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
      exact reply_phase_on inv mi initEmpty step (fun now => other (Option.some.inj (cur.symm.trans now)))
    | resume t a => exact childRetryPhase inv mi child step
    | schedule t => exact schedule_other_phase mi child hidden step
    | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from child).elim
  intro t found
  change (e.after.external.task? pid1).map Task.phase = (e.before.external.task? pid1).map Task.phase at same
  rw [found] at same
  obtain ⟨t', hit, phase⟩ := Option.map_eq_some_iff.mp same
  exact ⟨t', hit, phase⟩

/-- `hidden_phase` at a source with its `SourceFacts`. -/
theorem hidden_phase_src {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (child : ChildDecision e) :
    ∀ t, e.before.external.task? pid1 = some t →
      ∃ t', e.after.external.task? pid1 = some t' ∧ t'.phase = t.phase :=
  hidden_phase_on inv src.machine (Sub.MTruncate.InitSig.carried inv src) step hidden child

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
