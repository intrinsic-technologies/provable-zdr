import ProvableZdr.Gate.Proof.Sub.KfChild.QuietReplyCall
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietBlocked
import ProvableZdr.Gate.Proof.Sub.KfChild.ReplySig
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorHandler
import ProvableZdr.Gate.Proof.Machine.BlockedReply
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup

/-! # A call by the child

The caller is the only task besides PID 1 (`childApart`), and an engine row of the result was
an engine row of the source or is the caller of `execve` (`engine_descriptor_handler`), so only
the caller's row matters. By the handler's outcome:

* returns: delivery to the caller (`ownerCalm_return`, from `DeliveryCalm`);
* exits: the caller has exit work (`exiting_of_exits`);
* executes: only `execve` executes (`executes_59`); its `SigStep` keeps the selected task in the
  caller's group, which is the caller, and delivery to it is calm;
* blocked: an engine `read`, `write`, `readv` or `writev` (`engine_blocked_number`); the walk
  keeps the caller's row calm (`blocked_calm`), and blocking keeps every signal view. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.KfSigkill

/-- Only `execve` executes. -/
theorem executes_59 {s answers t r} (mi : MachineInv s) {call : KernelData.PendingSyscall s.external t}
    (pend : s.external.pendingSyscall? t = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    {ip sp} (out : r.outcome = .executes ip sp) : Engine.syscallNumber call.entry.context = 59 := by
  have census := KernelFrame.pending_census mi call
  have no (q : Walk.NoRestore r.outcome) : False := q.2 ip sp out
  rcases child_reply_census_split _ census with closed | fields | remaining
  · exact (no (KernelFrame.childHandlerKept mi call (.inl closed) ran).2.2).elim
  · exact (no (KernelFrame.childHandlerKept mi call (.inr fields) ran).2.2).elim
  · have split : (Engine.syscallNumber call.entry.context).toNat = 2 ∨
        (Engine.syscallNumber call.entry.context).toNat = 59 ∨
        (Engine.syscallNumber call.entry.context).toNat = 57 ∨
        (Engine.syscallNumber call.entry.context).toNat = 231 := by
      simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at remaining ⊢
      omega
    rcases split with opens | exec | fork | group
    · exact (no (KernelFrame.openKept mi call (BitVec.eq_of_toNat_eq opens) ran).2.2).elim
    · exact BitVec.eq_of_toNat_eq exec
    · exact (no (KernelFrame.forkKept mi call pend (BitVec.eq_of_toNat_eq fork) ran).2.2).elim
    · exact (no (KernelFrame.exitGroupKept mi call (BitVec.eq_of_toNat_eq group) ran).2.2).elim

/-- A blocked engine call is a `read`, `write`, `readv` or `writev`. -/
theorem engine_blocked_number {s answers tid r} (mi : MachineInv s) (child : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (engine : childExecutable s tid = some 4)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) :
    (Engine.syscallNumber call.entry.context).toNat ∈ [0, 1, 19, 20] := by
  have listed := (mi.childCalls.engine.pending tid child call engine).1.allowed
  obtain ⟨_, facts⟩ := mi.procs
  have returning (n : BitVec 64) {body} (which : catalog.lookup n = some (Handler.returning body))
      (nr : Engine.syscallNumber call.entry.context = n) : False := by
    rw [nr] at ran
    obtain ⟨_, _, _, _, _, out, _⟩ := Files.dispatch_return which ran
    rw [blocked] at out
    cases out
  simp only [Llama2c.allowedNumbers, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · rw [n]; decide
  · rw [n]; decide
  · exact (returning 2 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 3 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 8 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 9 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 10 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 11 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 12 rfl (BitVec.eq_of_toNat_eq n)).elim
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := KernelFrame.ioctlSite mi call nr
    rw [nr] at ran
    exact (BlockEntry.ioctl site ran blocked).elim
  · rw [n]; decide
  · rw [n]; decide
  · exact (returning 158 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 218 rfl (BitVec.eq_of_toNat_eq n)).elim
  · have exits := (Procs.ExitGroupCall.dispatchResult mi facts call (BitVec.eq_of_toNat_eq n) ran).1
    rw [blocked] at exits
    cases exits

/-- The caller's row after a child call. -/
theorem child_owner_calm {s u es answers} (mi : MachineInv s)
    (deliveryCalm : DeliveryCalm) (pending : SigPending)
    {tid : Tid} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result)
    (pend : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp) (child : tid ≠ pid1)
    (sourceEngine : childExecutable s tid = some 4 ∨ Engine.syscallNumber call.entry.context = 59) :
    CalmRow u.external tid := by
  obtain ⟨cur, callFound, callPhase⟩ := pendingSyscall_lookup call
  have apart := KernelFrame.childApart mi callFound child
  cases out : r.outcome with
  | returns v => exact ownerCalm_return deliveryCalm ready out done_
  | restores c f => exact absurd out (noRestore c f)
  | exits =>
    intro t p found group active live clean
    rw [(completeSyscall_exits out done_).1] at found
    have := exiting_of_exits out done_ found
    simp [active] at this
  | executes ip sp =>
    obtain ⟨q, caller, before, current, callerFound, beforeFound, sameProc, calm⟩ :=
      exec_calm deliveryCalm ready out done_
    have nr := executes_59 mi pend ran out
    obtain ⟨_, facts⟩ := mi.procs
    obtain ⟨init, initFound, initGroup, _⟩ := mi.pid1.pid1Process.task
    have readyS := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    have leader : call.task.process.leaderTid = tid := by
      rw [facts.leaders tid call.task callFound]; rfl
    have alone : ∀ q t, s.external.task? q = some t → t.process = call.task.process → q = tid := by
      intro q t got same
      rcases apart.2.1 q t got with e | e
      · exact e
      · subst e
        obtain rfl := Option.some.inj (initFound.symm.trans got)
        exact absurd (same.symm.trans initGroup) apart.1
    rw [nr] at ran
    have sig := pending.handler_59_sig cur readyS mi.sockets callFound callPhase leader alone ran
    obtain ⟨b, was⟩ := Option.isSome_iff_exists.mp (sig.back q (by simp [callerFound]))
    have proc := sig.process q caller b callerFound was
    obtain rfl := Option.some.inj (beforeFound.symm.trans callFound)
    obtain rfl : q = tid := alone q b was (proc.symm.trans sameProc)
    exact calm
  | blocked =>
    have engine : childExecutable s tid = some 4 := by
      rcases sourceEngine with e | nr
      · exact e
      · obtain ⟨_, facts⟩ := mi.procs
        have res := (Procs.ExecCall.dispatch_descriptors mi facts call nr ran).1
        rw [out] at res
        cases res
    have number := engine_blocked_number mi child call engine ran out
    have atR := blocked_calm mi call child engine number ran out
    obtain ⟨process, tasks⟩ := completeSyscall_blocked_signalView out done_
    have same : u.external.processes = r.kernel.processes := congrArg Prod.fst process
    exact atR.of_views (tasks tid) (fun q p got =>
      ⟨p, by simpa only [KernelData.process?, same] using got, rfl⟩)

/-- A call by the child keeps the engine quiet. -/
theorem child_syscall_quiet {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (deliveryCalm : DeliveryCalm) (pending : SigPending)
    (step : Engine.step P s (.reply answers) = .next u es)
    {tid : Tid} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result)
    (pend : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (after : KernelFrame.Completion r.kernel u.external) (child : tid ≠ pid1) : EngineQuiet u := by
  obtain ⟨_, callFound, _⟩ := pendingSyscall_lookup call
  have apart := KernelFrame.childApart mi callFound child
  obtain ⟨o, sigC⟩ := completion_sig ready noRestore done_
  have frame := KernelFrame.engine_descriptor_handler inv mi step call rfl pend ran
  apply engineQuiet_of_rows
  intro q t q_pid1 found engine active
  obtain ⟨mid, was, keeps⟩ := after.child.tasks q t found
  have midEngine : childExecutable {s with external := r.kernel} q = some 4 := by
    rw [← childExecutable_of_task (s := {s with external := r.kernel}) (u := u) after.child.exe
      found was keeps.1]
    exact engine
  have midActive : ∀ w, mid.phase ≠ .exiting w := by
    intro w ph
    have := sigC.exiting q t mid found was (by simp [Task.exitWork, ph])
    simp [active] at this
  rcases frame q mid q_pid1 was midActive midEngine with ⟨⟨b, prior, _, bEngine⟩, _⟩ | ⟨⟨same, nr⟩, _⟩
  · obtain rfl : q = tid := (apart.2.1 q b prior).resolve_right q_pid1
    exact child_owner_calm mi deliveryCalm pending call r pend ran done_ ready
      noRestore child (.inl bEngine)
  · subst same
    exact child_owner_calm mi deliveryCalm pending call r pend ran done_ ready
      noRestore child (.inr nr)

end ProvableZdr.Gate.Proof.Sub.KfChild
