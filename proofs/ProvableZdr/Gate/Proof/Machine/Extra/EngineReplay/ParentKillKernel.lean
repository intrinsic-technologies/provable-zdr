import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKill
import ProvableZdr.Gate.Proof.Machine.Fields.MasksRows
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUserProofs
open TwoProcessFrame

/-- The active attempt identifies the signal recipient. While its task and group are live,
PID 1 has permission to send SIGKILL, the leader accepts it, and the syscall returns zero.
The group exit is visible in the state resumed by PID 1. -/
theorem liveParentKillCommit {h s w answers u es c i q tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (number : c.nr = 62) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid)
    (live : childLive tid s = true) :
    gateSentKill tid ⟨s, .reply answers, u, es⟩ = true ∧
    ∃ p, u.external.process? tid.toProcessId = some p ∧ p.groupExit = some (.killed Signal.SIGKILL false) := by
  have scanned := Contracts.Attempt.call_reply rfl call
  rw [parent] at scanned
  obtain ⟨ref, _, nr, args, result⟩ := scanned
  obtain ⟨current, present, phase⟩ := pendingSyscall_lookup ref
  obtain ⟨⟨j, target, targetTid, chosen, found, _, childAt, lo, hi, arg, _, family, group, _⟩, sig⟩ :=
    inv.endpoint.refined.kill.pending ref.task ref.entry present (.inl phase) (nr.symm.trans number)
  cases Option.some.inj (active.symm.trans chosen)
  cases Option.some.inj (row.symm.trans found)
  cases Option.some.inj (child.symm.trans childAt)
  cases taskAt : s.external.task? tid with
  | none => simp [childLive, taskAt] at live
  | some task =>
    simp only [childLive, taskAt, group, Option.any_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at live
    obtain ⟨taskLive, ⟨freshGroup, freshStatus⟩, _⟩ := live
    have masks := MaskSteps.Rows.of_fields src.machine.masks
    have freshQueue : family.sharedPending.any (·.number == Signal.SIGKILL) = false := by
      apply List.any_eq_false.mpr
      intro info mem
      cases hit : info.number == Signal.SIGKILL with
      | false => decide
      | true =>
        have dying := masks.queue tid task family taskAt group taskLive freshGroup info (.inr mem)
          (beq_iff_eq.mp hit)
        simp [freshStatus] at dying
    obtain ⟨_, facts⟩ := src.machine.procs
    have other : tid ≠ pid1 := fun eq => by rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    have separate : tid.toProcessId ≠ .namespaceInit := fun eq => other (congrArg ProcessId.leaderTid eq)
    obtain ⟨init, initAt, owner, _⟩ := inv.endpoint.pid1Process.task
    cases Option.some.inj (present.symm.trans initAt)
    let raw := Engine.syscallArguments ref.entry.context
    have decoded : (⟨(raw.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
      simpa only [raw, arg] using Contracts.Attempt.setWidth_tid hi
    have idNat : (raw.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
    have signed := BitVec.toInt_eq_toNat_of_lt (x := raw.arg1.setWidth 32) (by
      change 2 * (raw.arg1.setWidth 32).toNat < 2 ^ 32
      change tid.val < 2 ^ 22 at hi
      omega)
    have cred := Sub.KfFields.Pid1Credentials.of_prefix inv (sourceMachines src) ref
    have cap : ref.task.credentials.capabilities.kill = true := by rw [cred]; decide
    have rawStep := kill_live s.external raw tid ref.task task family idNat
      (by rw [signed, idNat]; omega) (by rw [signed, idNat]; exact_mod_cast hi)
      (by change ((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
      (by change s.external.current.bind s.external.task? = some ref.task
          rw [show s.external.current = some pid1 from current]; exact present) cap taskAt group
      (facts.leaders tid task taskAt) (owner ▸ separate) separate taskLive (masks.mask _ _ taskAt)
      freshGroup freshStatus freshQueue answers (Engine.cpuInfo P)
    obtain ⟨r, dispatch, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call parent
    rw [number, args] at dispatch
    obtain ⟨last, handler, _, _, sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release
      (body := Kill.execute) rfl dispatch
    obtain ⟨out, eq⟩ := Prod.mk.inj (Except.ok.inj (handler.symm.trans rawStep))
    have kernel : r.kernel = killedChild s.external tid family := by
      rw [eq] at sweep
      exact sweep ⟨src.machine.pid1.noKvm.files, src.machine.pid1.noKvm.vms⟩
    have initAfter : r.kernel.task? pid1 = some ref.task := by
      rw [kernel]
      change (s.external.modifyTask tid _).task? pid1 = _
      rwa [task?_modifyTask, ite_eq_right other]
    have quiet (t) (at_ : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseqNotify = false := by
      cases Option.some.inj (initAfter.symm.trans at_)
      exact ⟨src.machine.pid1.pid1Quiet.not_pending present, src.machine.childCalls.refresh facts.tasks present⟩
    obtain ⟨caller, after⟩ := Contracts.Attempt.complete_returns out quiet done_
    rw [after, Contracts.Attempt.callValue_resumed] at result
    constructor
    · simp only [gateSentKill, call, Option.any_some, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨parent, number⟩, result⟩, args ▸ arg⟩, args ▸ sig⟩
    · apply Option.bind_eq_some_iff.mp
      rw [after]
      change ((r.kernel.process? tid.toProcessId).bind Process.groupExit) = _
      rw [kernel]
      exact killedChild_status _ _ _ group

/-- The replay window ends immediately before this reply exactly when the active attempt's
child is live. A late kill preserves every edge of the attempt. -/
theorem parentKillDeadline {h s w answers u es c i q tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (number : c.nr = 62) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid) :
    let window := attemptEdges (history h) q
    let e := Edge.mk s (.reply answers) u es
    (deadlinePrefix tid (window ++ [e]) = none ∧ childLive tid s = false) ∨
      (deadlinePrefix tid (window ++ [e]) = some window ∧ ¬ Unkilled u tid) := by
  cases live : childLive tid s with
  | false => exact .inl ⟨undeliveredParentKillCut inv call parent number active row (.inr live), rfl⟩
  | true =>
    obtain ⟨sent, p, found, status⟩ := liveParentKillCommit inv src step call parent number active row child live
    exact .inr (deliveredParentKillCut inv call parent number active row sent live found status)

end ProvableZdr.Gate.Proof.Extra.EngineReplay
