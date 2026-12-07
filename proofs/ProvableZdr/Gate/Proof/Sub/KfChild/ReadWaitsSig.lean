import ProvableZdr.Gate.Proof.Sub.KfChild.ReadWaitsReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigPlain
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReap
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReady

/-! # Blocked engine reads across the replies outside the closed census

`readWaits_reply_full` needs PID 1's replies to 0, 1, 9, 42 and 61 to keep every other task's
wait. Each of those handlers is a `KfSigkill.SigStep` for PID 1 (`handler_<n>_sig`), and so is the
completion (`completeSyscall_ready_sig`). The `waits` field of their composite is
`ParentPeerWaits`. This closes `ChildFds.readWaits_reply` without its premise. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- PID 1's handler for `read`, `write`, `mmap`, `connect` or `wait4` is a `SigStep` for PID 1. -/
theorem parent_handler_sig {s : KernelState} (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external pid1} {answers} {r : Syscalls.Result}
    (current : s.external.current = some pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (five : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,9,42,61]) :
    KfSigkill.SigStep pid1 s.external r.kernel := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have targets := ChildCases.callerTargets mi call
  obtain ⟨_, facts⟩ := mi.procs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at five
  rcases five with n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    exact KfSigkill.handler_0_sig current ready mi.sockets targets ran
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact KfSigkill.handler_1_sig current ready mi.sockets targets ran
  · rw [show Engine.syscallNumber call.entry.context = 9 from BitVec.eq_of_toNat_eq n] at ran
    exact KfSigkill.handler_9_sig current ran
  · rw [show Engine.syscallNumber call.entry.context = 42 from BitVec.eq_of_toNat_eq n] at ran
    exact KfSigkill.handler_42_sig mi.sockets current ran
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    exact KfSigkill.handler_61_sig current (KfSigkill.zombiesGone_of_facts facts) ran

/-- PID 1's handler for one of those five numbers and its completion keep the other tasks' waits. -/
theorem parent_peer_waits_sig {s u : KernelState} (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external pid1} {answers es} {r : Syscalls.Result}
    (current : s.external.current = some pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (ready : Files.DeliveryReady r.kernel) (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (noExec : ∀ ip sp, r.outcome ≠ .executes ip sp)
    (five : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,9,42,61]) :
    ParentPeerWaits s u := fun q e w other held =>
  ((parent_handler_sig mi current ran five).trans
    (KfSigkill.completeSyscall_ready_sig ready noExec noRestore done_)).waits q e w other held

/-- `ChildFds.readWaits_reply`, proved: the reply cases outside the closed child census keep every
blocked engine read. -/
theorem readWaits_reply_sig {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (outside : ∀ tid (call : KernelData.PendingSyscall s.external tid), tid ≠ pid1 →
      s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∉ closedReplyNumbers)
    (_backed : KernelFrame.AllEntriesBacked s.external) : ChildFds.BlockedReadPipe u := by
  refine readWaits_reply_full inv mi step outside ?_
  intro call pending five
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
  cases KernelFrame.reply mi step with
  | @syscall tid call' r pending' ran done_ _ _ ready noRestore init _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨cur', _, _⟩ := pendingSyscall_lookup call'
    cases Option.some.inj (cur.symm.trans cur')
    cases Option.some.inj (pending.symm.trans pending')
    exact parent_peer_waits_sig mi cur ran done_ ready noRestore (init rfl) five
  | exit r current found' phase' _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (cur.symm.trans current)
    cases Option.some.inj (found.symm.trans found')
    rw [phase'] at phase
    cases phase
  | start current found' phase' _ _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (cur.symm.trans current)
    cases Option.some.inj (found.symm.trans found')
    rw [phase'] at phase
    cases phase

/-- Replies outside the ordinary child-handler census preserve every blocked engine read. -/
theorem _root_.ProvableZdr.Gate.Proof.ChildFds.readWaits_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (outside : ∀ tid (call : KernelData.PendingSyscall s.external tid), tid ≠ pid1 →
      s.external.pendingSyscall? tid = some call →
      (Engine.syscallNumber call.entry.context).toNat ∉ closedReplyNumbers)
    (backed : KernelFrame.AllEntriesBacked s.external) : ChildFds.BlockedReadPipe u :=
  readWaits_reply_sig inv mi step outside backed

/-- `ChildFds` across a reply. Same name and statement as before; it moved here from
`Machine/ChildCases.lean`, whose import closure cannot reach the handler lemmas, when the
leaf `ChildFds.readWaits_reply` was closed (`readWaits_reply_sig`). -/
theorem _root_.ProvableZdr.Gate.Proof.ChildCases.childFds_step_reply {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (source : Extra.ChildSource s) (backed : KernelFrame.AllEntriesBacked s.external)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildFds u := by
  refine ⟨(ChildCases.childFields_step_reply inv mi source step).2.1, ?_⟩
  by_cases ordinary : ∃ tid, ∃ call : KernelData.PendingSyscall s.external tid,
      tid ≠ Spec.Gate.pid1 ∧ s.external.pendingSyscall? tid = some call ∧
      (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers
  · obtain ⟨tid, call, child, lookup, closed⟩ := ordinary
    exact ChildCases.childReadWaits_closed mi call child lookup closed step
  · exact ChildFds.readWaits_reply inv mi step (fun tid call child lookup closed =>
      ordinary ⟨tid, call, child, lookup, closed⟩) backed

end ProvableZdr.Gate.Proof.Sub.KfChild
