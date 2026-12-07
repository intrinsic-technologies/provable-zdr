import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillLifetime

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The current attempt cannot already record a kill. Its active window includes the
recorded fork, kills before this fork are excluded by the monitor, and the instruction
trace excludes them after it. -/
theorem ForkResultAt.no_kill {h s w word numbers i q} (r : ForkResultAt h word numbers)
    (inv : Invariant installed h s w) (noFork : 57 ∉ numbers) (noKill : 62 ∉ numbers)
    (act : (monAt installed h).active = some i) (get : (monAt installed h).attempts[i]? = some q)
    (child : q.child = some ⟨word.toInt.toNat⟩) : q.kill = none := by
  obtain ⟨pre,f,post,fc,split,call,who,nr,value,only⟩ := r.origin
  let tid : Tid := ⟨word.toInt.toNat⟩
  have pos : 0 < tid.val := by have hp := r.positive; change 0 < word.toInt.toNat; omega
  have forkValue : fc.result = some (Int.ofNat tid.val) := by
    simpa only [tid, Int.ofNat_eq_natCast, Int.toNat_of_nonneg (Int.le_of_lt r.positive)] using value
  have quiet := Launch.send82Quiet_of_invariant inv
  have open_ := ((Launch.strictWindowInv_monAt installed h (fun k hk => quiet k (Nat.le_of_lt hk))).win.open_iff
    i q get).mpr act
  have edges : attemptEdges (history h) q = h.drop (q.beginAt + 1) := by
    change (h.take (q.finishAt.getD h.length + 1)).drop _ = _
    rw [open_, Option.getD_none, List.take_of_length_le (by omega)]
  have processes := inv.endpoint.refined.attempts.processes i q get
  obtain ⟨_,_,x,mem,c,hit,parent,num,_⟩ := processes.child tid child
  have starts : q.beginAt + 1 ≤ pre.length := by
    apply Nat.le_of_not_gt
    intro late
    rw [edges,split,show q.beginAt + 1 = pre.length + 1 + (q.beginAt + 1 - (pre.length + 1)) by omega,
      ← List.drop_drop, show (pre ++ f :: post).drop (pre.length + 1) = post by
        rw [← List.drop_drop, List.drop_left]; rfl] at mem
    exact noFork (num ▸ only x (List.mem_of_mem_drop mem) c hit parent)
  have window : attemptEdges (history h) q = pre.drop (q.beginAt + 1) ++ f :: post := by
    rw [edges, split, List.drop_append_of_le_length starts]
  have before := (Launch.attempt_fork_window installed (history h) inv.endpoint.monitor
    (fun k hk => quiet k (Nat.le_of_lt hk)) get window call who nr forkValue pos).2.1
  cases killed : q.kill with
  | none => rfl
  | some n =>
    obtain ⟨_,_,y,member,d,called,pid,num,_,_,_⟩ := processes.kill n killed
    rw [window] at member
    rcases List.mem_append.mp member with early | rest
    · exact (before y early d called pid num).elim
    · rcases List.mem_cons.mp rest with rfl | after
      · cases Option.some.inj (called.symm.trans call)
        omega
      · exact (noKill (num ▸ only y after d called pid)).elim

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
