import ProvableZdr.Gate.Proof.Sub.KfChild.QuietReplyChild

/-! # The engine stays quiet across a reply

By `KernelFrame.reply`:

* a call by PID 1: the handler keeps the child rows (`pid1_handler_keeps`), completion is a
  `SigStep` for PID 1 (`completeSyscall_ready_sig`), and an engine row of the result was an
  engine row of the source (`engine_descriptor_handler`, the caller being PID 1);
* a call by the child: `child_syscall_quiet`;
* an exit stage: the exiting task is the lone child and keeps its exit work
  (`SigPending.exiting_edge_sig`), so no other row is left;
* a child start: the started task is the lone child (`mi.pid1.settled`), and its row is calm
  after delivery (`DeliveryCalm`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.KfSigkill

/-- A call by PID 1 keeps the engine quiet. -/
theorem pid1_syscall_quiet {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pending : SigPending) (step : Engine.step P s (.reply answers) = .next u es)
    (call : KernelData.PendingSyscall s.external pid1) (r : Syscalls.Result)
    (pend : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp) (noExec : ∀ ip sp, r.outcome ≠ .executes ip sp)
    (after : KernelFrame.Completion r.kernel u.external) : EngineQuiet u := by
  have sigC := completeSyscall_ready_sig ready noExec noRestore done_
  have frame := KernelFrame.engine_descriptor_handler inv mi step call rfl pend ran
  have keeps := pid1_handler_keeps inv mi pending call pend ran
  apply engineQuiet_of_rows
  intro q t q_pid1 found engine active
  obtain ⟨mid, was, kept⟩ := after.child.tasks q t found
  have midEngine : childExecutable {s with external := r.kernel} q = some 4 := by
    rw [← childExecutable_of_task (s := {s with external := r.kernel}) (u := u) after.child.exe
      found was kept.1]
    exact engine
  have midActive : ∀ w, mid.phase ≠ .exiting w := by
    intro w ph
    have := sigC.exiting q t mid found was (by simp [Task.exitWork, ph])
    simp [active] at this
  rcases frame q mid q_pid1 was midActive midEngine with ⟨⟨b, prior, _, bEngine⟩, _⟩ | ⟨⟨same, _⟩, _⟩
  · rcases keeps with keeps | alone
    · exact ((keeps q q_pid1 q_pid1 (RowQuiet.source mi q_pid1 bEngine)).of_sig sigC q_pid1
        q_pid1).calm
    · exact absurd (alone q b prior) q_pid1
  · exact absurd same q_pid1

/-- An exit stage keeps the engine quiet: the exiting task is the lone child. -/
theorem exit_quiet {s u : KernelState} {answers : List Answer} {r : Syscalls.Result} {es}
    {tid : Tid} {task : Task} {work : Task.ExitWork} (mi : MachineInv s) (pending : SigPending)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : EngineQuiet u := by
  have child : tid ≠ pid1 := by
    rintro rfl
    have idle := (mi.pid1.settled _ found).idle
    simp [Task.exitWork, phase] at idle
  have lone := KernelFrame.loneChild mi found child
  have sig := pending.exiting_edge_sig mi.sockets current found phase lone.group lone.parents ran done_
  apply engineQuiet_of_rows
  intro q t q_pid1 found' engine active
  obtain ⟨b, was⟩ := Option.isSome_iff_exists.mp (sig.back q (by simp [found']))
  obtain rfl : q = tid := (lone.alone q b was).resolve_right q_pid1
  have := sig.exiting q t task found' found (by simp [Task.exitWork, phase])
  simp [active] at this

/-- A child start keeps the engine quiet: the started task is the lone child, and delivery
leaves it calm. -/
theorem start_quiet {s u : KernelState} {answers : List Answer} {r : Syscalls.Result} {es}
    {tid : Tid} {task : Task} {ctx addr} (mi : MachineInv s) (deliveryCalm : DeliveryCalm)
    (found : s.external.task? tid = some task) (phase : task.phase = .starting ctx addr)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    EngineQuiet u := by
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
  have ownerCalm : CalmRow u.external tid := deliveryCalm P _ u tid r.events es _ _ readyPre done_
  apply engineQuiet_of_rows
  intro q t q_pid1 found' engine active
  obtain ⟨b, was⟩ := Option.isSome_iff_exists.mp (sig.back q (by simp [found']))
  obtain rfl : q = tid := (apart.2.1 q b was).resolve_right q_pid1
  exact ownerCalm

/-- (b) The engine stays quiet across a reply, from (a) `DeliveryCalm` and
the handler lemmas (`SigPending`). -/
theorem engineQuiet_reply (deliveryCalm : DeliveryCalm) (pending : SigPending) {h s w u es answers}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : EngineQuiet u := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pend ran done_ _ _ ready noRestore init _ _ _ _ _ _ _ _ _ _ _ after =>
    by_cases parent : tid = pid1
    · subst parent
      exact pid1_syscall_quiet inv mi pending step call r pend ran done_ ready noRestore (init rfl) after
    · exact child_syscall_quiet inv mi deliveryCalm pending step call r pend ran done_ ready
        noRestore after parent
  | exit r current found phase ran done_ _ _ _ _ _ _ _ =>
    exact exit_quiet mi pending current found phase ran done_
  | start current found phase ran done_ _ _ _ _ _ _ _ _ =>
    exact start_quiet mi deliveryCalm found phase ran done_

end ProvableZdr.Gate.Proof.Sub.KfChild
