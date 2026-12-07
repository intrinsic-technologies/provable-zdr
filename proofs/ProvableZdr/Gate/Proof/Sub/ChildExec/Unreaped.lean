import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Contracts.Launch.ChildOutcome
import ProvableZdr.Gate.Proof.Sub.MTruncate.Gone
import ProvableZdr.Gate.Contracts.Launch.WaitCallRegisters

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- An exact successful wait clears this child, whatever the previous outstanding PID was. -/
private theorem wait_clears {x : Edge} {c : Call} {tid : Tid} (old : Option Tid)
    (seen : x.call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (flags : c.args.arg3 = 0)
    (res : c.result = some (Int.ofNat tid.val)) : childAfter old x ≠ some tid := by
  cases old with
  | none => simp [childAfter, seen, who, nr, res]
  | some prev =>
    by_cases same : prev = tid
    · subst prev; simp [childAfter, seen, who, nr, res, arg, flags]
    · simp only [childAfter, seen, who, ne_eq, not_true_eq_false, ite_false, nr, res]
      split <;> simp [same]

/-- PID 1 cannot already have reaped the active child named in a drain read's wait witness.
Its measured wait passes zero flags, and this attempt has no second completed fork. -/
theorem unreapedExact {h s w tid task i q} {k : Nat} {x : Edge} {c : Call} (inv : Invariant installed h s w)
    (other : tid ≠ pid1) (found : s.external.task? tid = some task)
    (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
    (child : q.child = some tid) (pos : (attemptEdges (history h) q)[k]? = some x)
    (call : x.call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (res : c.result = some (Int.ofNat tid.val)) : False := by
  have quiet : ∀ k < h.length, Launch.Send82Quiet (monAt installed (h.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk)
  have open_ := ((Launch.strictWindowInv_monAt installed h quiet).win.open_iff _ _ row).mpr active
  have live := (inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other
  obtain ⟨pre, fork, suffix, fc, cut, _, seen, parent, number, born⟩ := forked_attempt_suffix inv row child
  have lo := ((inv.endpoint.refined.attempts.processes i q row).child tid child).1
  obtain ⟨_, _, noWait, noFork, _⟩ := Launch.attempt_fork_window installed (history h)
    inv.endpoint.monitor quiet row cut seen parent number born (by omega)
  have inside := List.mem_of_getElem? pos
  rw [cut] at inside
  rcases List.mem_append.mp inside with early | after
  · exact noWait _ early _ _ call who nr res
  rcases List.mem_cons.mp after with eq | later
  · subst x
    obtain rfl := Option.some.inj (seen.symm.trans call)
    omega
  obtain ⟨middle, rest, divide⟩ := List.append_of_mem later
  let before := h.take (q.beginAt + 1) ++ pre ++ fork :: middle
  have part : h = before ++ x :: rest := by
    have base : h.drop (q.beginAt + 1) = pre ++ fork :: suffix := by
      have all : h.take (h.length + 1) = h := List.take_of_length_le (by omega)
      simpa [attemptEdges, history, open_, all] using cut
    simpa [before, List.append_assoc, base, divide] using (List.take_append_drop (q.beginAt + 1) h).symm
  have atX : h[before.length]? = some x := by conv => lhs; rw [part]; simp
  obtain ⟨_, prev⟩ := inv.prefix before.length x atX
  obtain ⟨_,regs⟩ := pid1_call_measured prev.sourceFacts.machine.pid1Ctx call who
  let old := outstandingChild before
  have cleared := wait_clears old call who nr arg (regs.wait nr).1 res
  have tail := Sub.MTruncate.fold_noFork rest (childAfter old x) (fun y mem =>
    noFork y (by rw [divide]; simp [mem]))
  have folded : rest.foldl childAfter (childAfter old x) = some tid := by
    calc _ = outstandingChild (before ++ x :: rest) := by simp [old, outstandingChild, List.foldl_append]
         _ = some tid := (congrArg outstandingChild part).symm.trans live.symm
  rcases tail with same | gone
  · exact cleared (same.symm.trans folded)
  · rw [gone] at folded; contradiction

end ProvableZdr.Gate.Proof.Sub.ChildExec
