import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietBase
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietReplyStages
import ProvableZdr.Gate.Proof.Sub.KfChild.Delivery
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReap
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExit
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigPlain
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigFork
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof

/-! # `GateCalm` across a reply

By `KernelFrame.reply`:

* a call by PID 1: every row other than PID 1's was calm at the source (`source_calm`: the gate
  rows by `GateCalm`, the engine rows by `EngineQuiet`), hence quiet (`rowQuiet_of_calm`); the
  handler keeps them (`pid1_keeps`, the handler `SigStep`s), a fork adds only a fresh child
  with no pending signal and no wake (`fork_rows_quiet`), and completion is a `SigStep` for PID 1;
* a call by the child: no task is created (`child_back`), so the only row left is the caller's.
  A returning call ends in delivery (`DeliveryCalm`), an exiting call leaves exit work, an
  executing call is `execve`, and a blocked call is an engine transfer (`child_owner_calm`) or a
  gate `write`/`pause` (`GateBlocked`);
* an exit stage keeps the lone child's exit work; a clone start delivers to the lone child. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.Sub.KfChild ProvableZdr.Gate.Proof.KfSigkill

/-- The handler lemmas, as `KfChild.SigPending`. -/
theorem sigPendingProved : SigPending :=
  ⟨@KfSigkill.handler_0_sig, @KfSigkill.handler_1_sig, @KfSigkill.handler_16_sig,
    @KfSigkill.handler_19_sig, @KfSigkill.handler_20_sig, @KfSigkill.handler_59_sig,
    @KfSigkill.handler_61_sig, @KfSigkill.exiting_edge_sig⟩

/-- A blocked call of a gate child (not the engine) leaves the caller's row calm. -/
def GateBlocked : Prop :=
  ∀ {h s w answers r} {tid : Tid}, Invariant installed h s w → SourceFacts h s →
    ∀ (call : KernelData.PendingSyscall s.external tid), tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    r.outcome = .blocked → CalmRow r.kernel tid

/-- At a source with a pending call, every row other than PID 1's is calm: the selected one by
G1, an engine row by `EngineQuiet`, a gate row by `GateCalm`. -/
theorem source_calm {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : GateCalm s) {tid : Tid} (call : KernelData.PendingSyscall s.external tid) {q : Tid}
    (child : q ≠ pid1) : CalmRow s.external q := by
  by_cases cur : s.external.current = some q
  · have g1 := KfSigkill.gateQuiet KfSigkill.pid1ResumeOthers inv src
    obtain ⟨sel, callFound, _⟩ := pendingSyscall_lookup call
    obtain rfl : tid = q := Option.some.inj (sel.symm.trans cur)
    intro t p found _ _ _ _
    rw [callFound] at found
    cases found
    exact g1 tid call.task cur child callFound (KfSigkill.pending_running call)
  · by_cases engine : childExecutable s q = some 4
    · exact CalmRows.of_quiet src.machine.childCalls.quiet q ⟨child, engine⟩
    · exact old q ⟨child, engine, cur⟩

/-- Copy of `KfChild.pid1_handler_keeps` (Sub/KfChild/QuietReplyCall.lean) with
the handler lemmas, for a call other than `fork`. -/
theorem pid1_keeps {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (_pend : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (notFork : Engine.syscallNumber call.entry.context ≠ 57) :
    KeepsExcept pid1 s.external r.kernel := by
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, facts⟩ := mi.procs
  have listed := registers.1.allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_0_sig cur ready mi.sockets (KernelFrame.callerTargets mi call) ran)
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_1_sig cur ready mi.sockets (KernelFrame.callerTargets mi call) ran)
  · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_2_sig cur ran)
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_3_sig mi.sockets cur ran)
  · rw [show Engine.syscallNumber call.entry.context = 9 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_9_sig cur ran)
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := KernelFrame.ioctlSite mi call nr
    rw [nr] at ran
    exact .of_sig (handler_16_sig cur ready site ran)
  · rw [show Engine.syscallNumber call.entry.context = 34 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_34_sig cur ran)
  · obtain ⟨family, kind, protocol⟩ := registers.1.socket n
    rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_41_sig family kind protocol cur ran)
  · rw [show Engine.syscallNumber call.entry.context = 42 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_42_sig mi.sockets cur ran)
  · exact (notFork (BitVec.eq_of_toNat_eq n)).elim
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_61_sig cur (KfSigkill.zombiesGone_of_facts facts) ran)
  · rw [show Engine.syscallNumber call.entry.context = 62 from BitVec.eq_of_toNat_eq n] at ran
    exact kill_keeps inv call n ran
  · rw [show Engine.syscallNumber call.entry.context = 228 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_frame (clock_rows ran)
  · rw [show Engine.syscallNumber call.entry.context = 230 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_230_sig cur ran)
  · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_293_sig cur ran)
  · rw [show Engine.syscallNumber call.entry.context = 318 from BitVec.eq_of_toNat_eq n] at ran
    exact .of_sig (handler_318_sig cur ran)

/-- PID 1's fork from a state with no other task: the only other row of the result is the fresh
child, with no pending signal and no wake (`fork_handler_signal_state`). The lookups are those of
`fork_ranged` (Sub/KfSigkill/SigFork.lean). -/
theorem fork_rows_quiet {s : KernelState} {args answers cpu r} (mi : MachineInv s)
    (selected : s.external.current = some pid1)
    (alone : ∀ q t, s.external.task? q = some t → q = pid1)
    (dispatched : Syscalls.execute s.external 57 args answers cpu = .ok r) :
    ∀ q, q ≠ pid1 → RowQuiet r.kernel q := by
  obtain ⟨_, v, last, ran, same, _⟩ := ForkRows.result_raw mi selected dispatched
  rw [same]
  intro q q1 t p found _ _ _
  rcases fork_result_bounds _ _ _ ran with err | ⟨lo, hi⟩
  · rw [fork_nonpositive_keeps_kernel selected (Int.le_of_lt err) ran] at found
    exact absurd (alone q t found) q1
  obtain ⟨rest, packet, fresh⟩ := fork_answer_of_positive selected (by omega) ran
  obtain ⟨parent, entry, group, space, files, fs, caller, pending, proc, vm, table, context, spec⟩ :=
    fork_success_lookups ran
  let n := v.toInt.toNat
  have positive : 1 < n := by dsimp [n]; omega
  have small : n < pidMaxLimit := by dsimp [n]; omega
  have converted : BitVec.ofNat 64 n = v := by
    change BitVec.ofInt 64 (Int.ofNat v.toInt.toNat) = v
    simp [Int.toNat_of_nonneg (show 0 ≤ v.toInt by omega)]
  have raw : Fork.execute.run {kernel := s.external, answers := .value n :: rest, cpu} =
      .ok (BitVec.ofNat 64 n, last) := by rw [converted, ← packet]; exact ran
  obtain ⟨⟨signals, _⟩, _, others, _, _⟩ := fork_handler_signal_state selected caller pending proc vm
    table context spec n positive small fresh rest cpu raw
  by_cases eq : (⟨n⟩ : Tid) = q
  · subst eq
    rw [found] at signals
    simp only [Option.any_some, Bool.and_eq_true] at signals
    obtain ⟨⟨⟨empty, wake⟩, _⟩, _⟩ := signals
    have empty' : t.pendingSignals = [] := List.isEmpty_iff.mp empty
    have wake' : t.sharedSignalWake = false := by simpa using wake
    simp [Task.signalPending, Task.unblockedSignals, empty', wake']
  · -- PID 1 is the caller, so a row other than PID 1's and the child's is kept.
    rw [others q eq, if_neg (Ne.symm q1)] at found
    exact absurd (alone q t found) q1

/-- A call by PID 1 keeps every gate row calm. -/
theorem pid1_call {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : GateCalm s) (call : KernelData.PendingSyscall s.external pid1) (r : Syscalls.Result)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (noExec : ∀ ip sp, r.outcome ≠ .executes ip sp) : GateCalm u := by
  have mi := src.machine
  have sigC := completeSyscall_ready_sig ready noExec noRestore done_
  obtain ⟨cur, _, _⟩ := pendingSyscall_lookup call
  have rows : ∀ q, q ≠ pid1 → RowQuiet r.kernel q := by
    intro q q1
    by_cases nr : Engine.syscallNumber call.entry.context = 57
    · obtain ⟨_, facts⟩ := mi.procs
      have domain := facts.fork call pend nr
      have alone : ∀ q t, s.external.task? q = some t → q = pid1 := by
        intro q t got
        rcases domain.task q (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got))
          with one | none_
        · exact one
        · cases none_
      rw [nr] at ran
      exact fork_rows_quiet mi cur alone ran q q1
    · exact pid1_keeps inv mi call pend ran nr q q1 q1
        (rowQuiet_of_calm mi (source_calm inv src old call q1))
  intro q gate
  exact ((rows q gate.1).of_sig sigC gate.1 gate.1).calm

/-- A call by a child creates no task. -/
theorem child_back {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (common : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers →
      Handled s.external r.kernel)
    (openRows : Engine.syscallNumber call.entry.context = 2 → r.kernel.tasks = s.external.tasks ∧
      r.kernel.processes = s.external.processes)
    (exitGroup : Engine.syscallNumber call.entry.context = 231 → Departs s.external r.kernel) :
    ∀ q, (r.kernel.task? q).isSome → (s.external.task? q).isSome := by
  intro q got
  obtain ⟨t, hit⟩ := Option.isSome_iff_exists.mp got
  obtain ⟨cur, callFound, callPhase⟩ := pendingSyscall_lookup call
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have listed : (Engine.syscallNumber call.entry.context).toNat ∈ childGateNumbers ∨
      (Engine.syscallNumber call.entry.context).toNat ∈ Llama2c.allowedNumbers := by
    by_cases engine : childExecutable s tid = some 4
    · exact .inr (mi.childCalls.engine.pending tid child call engine).1.allowed
    · exact .inl (mi.childCalls.gate.pending tid child call engine).allowed
  have census := KernelFrame.pending_census mi call
  rcases child_reply_census_split _ census with closed | fields | remaining
  · obtain ⟨old, was, _⟩ := (common closed).tasks q t hit
    simp [was]
  · simp only [fieldReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at fields
    rcases fields with dup | socket | arch | pipe
    · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq dup] at ran
      exact (handler_33_sig mi.sockets cur ran).back q got
    · exfalso
      rcases listed with l | l <;> rw [socket] at l <;> exact absurd l (by decide)
    · obtain ⟨_, eq | eq⟩ := Procs.arch_result mi call (BitVec.eq_of_toNat_eq arch) ran <;> subst eq
      · exact got
      · change ((s.external.setTask tid _).task? q).isSome = true at got
        rw [task?_setTask] at got
        split at got
        · rename_i same
          subst same
          simp [callFound]
        · exact got
    · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq pipe] at ran
      exact (handler_293_sig cur ran).back q got
  · have split : (Engine.syscallNumber call.entry.context).toNat = 2 ∨
        (Engine.syscallNumber call.entry.context).toNat = 59 ∨
        (Engine.syscallNumber call.entry.context).toNat = 57 ∨
        (Engine.syscallNumber call.entry.context).toNat = 231 := by
      simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at remaining ⊢
      omega
    rcases split with opens | exec | fork | group
    · have tasks := (openRows (BitVec.eq_of_toNat_eq opens)).1
      simpa only [KernelData.task?, tasks] using got
    · obtain ⟨_, facts⟩ := mi.procs
      obtain ⟨init, initFound, initGroup, _⟩ := mi.pid1.pid1Process.task
      have apart := KernelFrame.childApart mi callFound child
      have leader : call.task.process.leaderTid = tid := by
        rw [facts.leaders tid call.task callFound]; rfl
      have alone : ∀ q t, s.external.task? q = some t → t.process = call.task.process → q = tid := by
        intro q t got same
        rcases apart.2.1 q t got with e | e
        · exact e
        · subst e
          obtain rfl := Option.some.inj (initFound.symm.trans got)
          exact absurd (same.symm.trans initGroup) apart.1
      rw [show Engine.syscallNumber call.entry.context = 59 from BitVec.eq_of_toNat_eq exec] at ran
      exact (handler_59_sig cur ready mi.sockets callFound callPhase leader alone ran).back q got
    · exfalso
      rcases listed with l | l <;> rw [fork] at l <;> exact absurd l (by decide)
    · obtain ⟨old, was, _⟩ := (exitGroup (BitVec.eq_of_toNat_eq group)).tasks q t hit
      simp [was]

/-- The caller's row after a call by a child. -/
theorem child_owner {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (blocked : GateBlocked) {tid : Tid} (call : KernelData.PendingSyscall s.external tid)
    (r : Syscalls.Result) (pend : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp) (child : tid ≠ pid1) :
    CalmRow u.external tid := by
  have mi := src.machine
  by_cases engine : childExecutable s tid = some 4 ∨ Engine.syscallNumber call.entry.context = 59
  · exact child_owner_calm mi delivery_calm sigPendingProved call r pend ran done_ ready noRestore
      child engine
  obtain ⟨gate, notExec⟩ := not_or.mp engine
  cases out : r.outcome with
  | returns v => exact ownerCalm_return delivery_calm ready out done_
  | restores c f => exact absurd out (noRestore c f)
  | exits =>
    intro t p found group active live clean
    rw [(completeSyscall_exits out done_).1] at found
    have := exiting_of_exits out done_ found
    simp [active] at this
  | executes ip sp => exact absurd (executes_59 mi pend ran out) notExec
  | blocked =>
    have atR := blocked inv src call child gate ran out
    obtain ⟨process, tasks⟩ := completeSyscall_blocked_signalView out done_
    have same : u.external.processes = r.kernel.processes := congrArg Prod.fst process
    exact atR.of_views (tasks tid) (fun q p got =>
      ⟨p, by simpa only [KernelData.process?, same] using got, rfl⟩)

/-- A call by a child keeps every gate row calm: the caller's is the only row left. -/
theorem child_call {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (blocked : GateBlocked) {tid : Tid} (call : KernelData.PendingSyscall s.external tid)
    (r : Syscalls.Result) (pend : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (common : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers →
      Handled s.external r.kernel)
    (openRows : Engine.syscallNumber call.entry.context = 2 → r.kernel.tasks = s.external.tasks ∧
      r.kernel.processes = s.external.processes)
    (exitGroup : Engine.syscallNumber call.entry.context = 231 → Departs s.external r.kernel)
    (after : KernelFrame.Completion r.kernel u.external) (child : tid ≠ pid1) : GateCalm u := by
  have mi := src.machine
  obtain ⟨_, callFound, _⟩ := pendingSyscall_lookup call
  have apart := KernelFrame.childApart mi callFound child
  have back := child_back mi call child ran common openRows exitGroup
  have owner := child_owner inv src blocked call r pend ran done_ ready noRestore child
  intro q gate t p found
  obtain ⟨mid, was, _⟩ := after.child.tasks q t found
  obtain ⟨b, prior⟩ := Option.isSome_iff_exists.mp (back q (by simp [was]))
  obtain rfl : q = tid := (apart.2.1 q b prior).resolve_right gate.1
  exact owner t p found

/-- An exit stage keeps every gate row calm: the exiting task is the lone child and keeps its
exit work. -/
theorem exit_calm {s u : KernelState} {answers : List Answer} {r : Syscalls.Result} {es}
    {tid : Tid} {task : Task} {work : Task.ExitWork} (mi : MachineInv s)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : GateCalm u := by
  have child : tid ≠ pid1 := by
    rintro rfl
    have idle := (mi.pid1.settled _ found).idle
    simp [Task.exitWork, phase] at idle
  have lone := KernelFrame.loneChild mi found child
  have sig := exiting_edge_sig mi.sockets current found phase lone.group lone.parents ran done_
  intro q gate t p found' _ active _ _
  obtain ⟨b, was⟩ := Option.isSome_iff_exists.mp (sig.back q (by simp [found']))
  obtain rfl : q = tid := (lone.alone q b was).resolve_right gate.1
  have := sig.exiting q t task found' found (by simp [Task.exitWork, phase])
  simp [active] at this

/-- A child start keeps every gate row calm: the started task is the lone child, and delivery
leaves it calm. -/
theorem start_calm {s u : KernelState} {answers : List Answer} {r : Syscalls.Result} {es}
    {tid : Tid} {task : Task} {ctx addr} (mi : MachineInv s)
    (found : s.external.task? tid = some task) (phase : task.phase = .starting ctx addr)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    GateCalm u := by
  have child : tid ≠ pid1 := by
    rintro rfl
    have good := (mi.pid1.settled _ found).phase
    rw [phase] at good
    exact good
  have apart := KernelFrame.childApart mi found child
  have sig := start_sig mi found phase ran done_
  have old := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have readyR : Files.DeliveryReady r.kernel := (Walk.run_action (Walk.cloneStart addr) ran).ready old
  have readyPre := ready_modifyTask readyR tid (fun t => {t with phase := .user}) (fun _ => rfl)
  have ownerCalm : CalmRow u.external tid := delivery_calm P _ u tid r.events es _ _ readyPre done_
  intro q gate t p found'
  obtain ⟨b, was⟩ := Option.isSome_iff_exists.mp (sig.back q (by simp [found']))
  obtain rfl : q = tid := (apart.2.1 q b was).resolve_right gate.1
  exact ownerCalm t p found'

/-- `GateCalm` across a reply, from the blocked gate call. -/
theorem gateCalm_reply_of (blocked : GateBlocked) {h s w u es answers}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (old : GateCalm s)
    (step : Engine.step P s (.reply answers) = .next u es) : GateCalm u := by
  have mi := src.machine
  cases KernelFrame.reply mi step with
  | @syscall tid call r pend ran done_ _ _ ready noRestore init common _ openRows _ _ _ _ _ _ _
      exitGroup after =>
    by_cases parent : tid = pid1
    · subst parent
      exact pid1_call inv src old call r pend ran done_ ready noRestore (init rfl)
    · exact child_call inv src blocked call r pend ran done_ ready noRestore common openRows
        exitGroup after parent
  | exit r current found phase ran done_ _ _ _ _ _ _ _ =>
    exact exit_calm mi current found phase ran done_
  | start current found phase ran done_ _ _ _ _ _ _ _ _ =>
    exact start_calm mi found phase ran done_

end ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
