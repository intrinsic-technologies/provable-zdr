import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Contracts.Sink.Kill

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls

/-- A measured SIGKILL targets the recorded child. Waking that group leaves the caller and event log intact. -/
theorem kill_reply_events {h s w u es answers} {r : Result} (p : KernelData.PendingSyscall s.external pid1)
    (inv : Invariant installed h s w) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  let args := Engine.syscallArguments p.entry.context
  have route : catalog.lookup 62 = some Kill.execute := rfl
  have present := (Attempt.ref_task p).1
  obtain ⟨active,sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl (Attempt.ref_task p).2.1) number
  obtain ⟨_,_,tid,_,_,_,_,lo,hi,idArg,groupAt,family,groupFound,_⟩ := active
  have idNat : (args.arg1.setWidth 32).toNat = tid.val := by
    have h32 : tid.val < 2^32 := Nat.lt_trans hi (by decide)
    have h64 : tid.val < 2^64 := Nat.lt_trans hi (by decide)
    simp [args,idArg,BitVec.toNat_setWidth,Nat.mod_eq_of_lt h64,Nat.mod_eq_of_lt h32]
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := congrArg Tid.mk idNat
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [idNat]
    change tid.val < 2^22 at hi
    omega
  have idInt := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent,lookup,owner,_⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (lookup.symm.trans present)
  obtain ⟨last,body,events,tasks⟩ := Cleanup.OpenEvents.dispatch_outcome_frame route ran
  have actual : (Kill.execute args).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = .ok (r.outcome,last) := body
  obtain ⟨⟨⟨n,returned⟩,_,_,kept⟩,empty⟩ := Sink.kill_child_handler_frame args (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩) p.selected present owner
      (group := tid.toProcessId) (by simpa only [decoded] using groupAt) groupFound (by
        rw [decoded]; rintro eq; rw [eq] at lo; exact (by decide : ¬ 1 < pid1.val) lo)
      (by intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega)
      (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
      (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) actual
  have quiet (t) (found : r.kernel.task? pid1 = some t) : t.signalPending = false := by
    have src : last.kernel.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using found
    cases Option.some.inj (src.symm.trans kept)
    exact inv.endpoint.pid1Quiet.not_pending present
  exact (Cleanup.completed_reply_value returned quiet done_).2.2.1.trans (events.trans empty)

end ProvableZdr.Gate.Contracts.Reply
