import ProvableZdr.Gate.Contracts.Launch.KillRecord

namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude ProvableZdr.Gate.Proof

/-- On a kill completion the observed monitor itself records the return.
The quiet device projections leave the active row in place before dispatch. -/
theorem kill_record_of_observe {m : Model} {a : Monitor} {e : Edge} {c : Call}
    {idx : Nat} {q : Attempt} {n : Int} {tid : Tid} {p : Process}
    (active : a.active = some idx) (row : a.attempts[idx]? = some q)
    (eligible : KillEligible a.session.phase q) (child : q.child = some tid)
    (seen : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 62)
    (result : c.result = some n) (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (sig : c.args.arg2 = 9)
    (group : e.before.external.process? tid.toProcessId = some p) (parent : p.parentThread = some pid1)
    (wire : e.events.filterMap m.vsock.output = []) (nsm : m.nsm.observe e = ([],[])) :
    ((observe m a e).attempts[idx]?).bind Attempt.kill = some n := by
  have record := kill_record_of_request (e := e) n active row eligible child nr arg sig
  obtain ⟨empty,waited,failed,go⟩ := eligible
  have armed : (q.killSleep || q.cleanupNeeded) = true := by
    rcases go with needed | ⟨sleep,_⟩ <;> simp [*]
  have lt := (Array.getElem?_eq_some_iff.mp row).1
  simp [observe,wire,nsm,seen,who,nr,result,active,row,child,group,parent,arg,sig,empty,
    waited,failed,armed,Nat.not_le.mpr lt]
  split <;> exact record

end ProvableZdr.Gate.Contracts.Attempt
