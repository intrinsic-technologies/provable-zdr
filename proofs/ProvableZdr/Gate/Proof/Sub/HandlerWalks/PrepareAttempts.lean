import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareClose
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampleHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Pid1OpenSites.Launch

/-- A completed fork leaves the same request sampled at every later prefix.
All actual fork observations have a result, including allocation failure. -/
theorem unsampled_no_fork {h s w i q} (inv : Invariant installed h s w)
    (machines : ∀ e ∈ h, MachineInv e.before) (active : Active h i q) (time : q.t = none)
    (e : Edge) (member : e ∈ attemptEdges (history h) q) (c : Call) (seen : e.call = some c)
    (who : c.tid = pid1) : c.nr ≠ 57 := by
  intro nr
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp member
  let k := q.beginAt + 1 + j
  change (((h.take _).drop (q.beginAt+1))[j]?) = some e at slot
  rw [List.getElem?_drop,List.getElem?_take] at slot
  split at slot
  · change h[k]? = some e at slot
    have inside := List.mem_of_getElem? slot
    obtain ⟨pre,tail,cut⟩ := List.append_of_mem inside
    obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp [cut])
    have prior : Invariant installed pre e.before v := by simpa [cut] using arch
    have ran := Pid1Stack.reached_edge_step inv.reached inside
    obtain ⟨n,res,_⟩ := fork_completed prior (machines e inside) ran seen who nr
    have fork : e.call = some ⟨pid1,57,c.args,some n⟩ := by rw [seen]; cases c; simp_all
    have sampled := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkSampleHistory
      ProvableZdr.Gate.Proof.Pid1Prov.noForkAtIndex) inv active.2 active.1
        (show q.beginAt < k by dsimp [k]; omega) (List.getElem?_eq_some_iff.mp slot).1
        (show h <+: h from ⟨[],by simp⟩) slot fork
    obtain ⟨old,found,stamp⟩ := sampled
    cases Option.some.inj (found.symm.trans active.2)
    simp [time] at stamp
  · cases slot

/-- Facts for the one record that is modified by a prepare call. Inactive
records have already finished, so extending the trace preserves their windows. -/
theorem attempts_of_childless_edit {h s w e i q f}
    (inv : Invariant installed h s w) (active : Active h i q)
    (arr : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts.modify i f)
    (child : (f q).child = none)
    (reader : ∀ sink, (f q).pipes[1]? = some sink → ∃ r, OutputReader (history (h ++ [e])) (f q) sink r)
    (proc : AttemptProcesses (attemptEdges (history (h ++ [e])) (f q)) (f q)) :
    AttemptRefinement installed (history (h ++ [e])) := by
  have sw := ReadParts.strictWindow_of_invariant inv
  have old := inv.endpoint.refined.attempts
  have casesAt {j : Nat} {x : Attempt} (found : (monitor installed (history (h ++ [e]))).attempts[j]? = some x) :
      ((monAt installed h).attempts[j]? = some x ∧
        attemptEdges (history (h ++ [e])) x = attemptEdges (history h) x) ∨ x = f q := by
    change (monAt installed (h ++ [e])).attempts[j]? = some x at found
    rw [arr,Array.getElem?_modify] at found
    split at found
    · rename_i same
      subst j
      rw [active.2] at found
      exact .inr (Option.some.inj found).symm
    · rename_i diff
      left
      refine ⟨found,?_⟩
      cases finish : x.finishAt with
      | some index => exact ReadParts.attemptEdges_snoc_finished finish ((sw.lt j x found).2 index finish)
      | none =>
        have hit := (sw.win.open_iff j x found).mp finish
        have same := Option.some.inj (active.1.symm.trans hit)
        exact (diff (by simp_all)).elim
  constructor
  · intro j x found p atP
    rcases casesAt found with ⟨prior,stable⟩ | rfl
    · obtain ⟨r,born⟩ := old.reader j x prior p atP
      exact ⟨r,⟨by simpa only [stable] using born.birth⟩⟩
    · exact reader p atP
  · intro j x found run proj
    rcases casesAt found with ⟨prior,stable⟩ | rfl
    · obtain ⟨r,d⟩ := old.drain j x prior run (by simpa only [childProjection,stable] using proj)
      exact ⟨r,⟨by simpa only [stable] using d.origin.birth⟩,
        by simpa only [stable] using d.resumedRead, by simpa only [drainReads,stable] using d.readsAfterWait,
        by simpa only [drainReads,stable] using d.chain, by simpa only [drainReads,stable] using d.output,
        by simpa only [drainReads,stable] using d.eof⟩
    · simp [childProjection,child] at proj
  · intro j x found drained run proj
    rcases casesAt found with ⟨prior,stable⟩ | rfl
    · obtain ⟨r,born,kept⟩ := old.beforeWaitDrained j x prior drained run
        (by simpa only [childProjection,stable] using proj)
      exact ⟨r,⟨by simpa only [stable] using born.birth⟩,by simpa only [beforeChild,stable] using kept⟩
    · simp [childProjection,child] at proj
  · intro j x found
    rcases casesAt found with ⟨prior,stable⟩ | rfl
    · exact stable ▸ old.processes j x prior
    · exact proc

private theorem active_window {h s w e i q} (inv : Invariant installed h s w)
    (active : Active h i q) :
    attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q ++ [e] := by
  have sw := ReadParts.strictWindow_of_invariant inv
  have finish := (sw.win.open_iff i q active.2).mpr active.1
  have born := (sw.lt i q active.2).1
  simp only [attemptEdges,finish,Option.getD_none,List.take_of_length_le (Nat.le_succ _)]
  rw [List.drop_append_of_le_length (by omega)]

/-- Both a failed prepare and a new pipe preserve the childless process fields.
The negative-fork witness, when required, lies in the old window. -/
theorem prepare_attempts {h s w e i q f} (inv : Invariant installed h s w)
    (machines : ∀ e ∈ h, MachineInv e.before) (active : Active h i q) (child : q.child = none)
    (time : q.t = none) (noFork : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57)
    (arr : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts.modify i f)
    (begin_ : (f q).beginAt = q.beginAt) (finish : (f q).finishAt = q.finishAt)
    (absent : (f q).child = none) (parent : (f q).parentFailed = q.parentFailed)
    (setup : (f q).setupFailed = false → q.setupFailed = false) (kill : (f q).kill = q.kill)
    (reader : ∀ sink, (f q).pipes[1]? = some sink →
      q.pipes[1]? = some sink ∨ ∃ r c bytes, e.call = some c ∧ c.tid = pid1 ∧ createdPipe e c = some sink ∧
        memory e.after pid1 c.args.arg1.toNat 4 = some bytes ∧ descriptorId e.after pid1 (little bytes) = some r ∧
        Llama2c.pipeBytes e.after sink = []) :
    AttemptRefinement installed (history (h ++ [e])) := by
  have win : attemptEdges (history (h ++ [e])) (f q) = attemptEdges (history h) q ++ [e] := by
    simpa only [attemptEdges,begin_,finish] using active_window (e := e) inv active
  have src := inv.endpoint.refined.attempts
  have old := src.processes i q active.2
  apply attempts_of_childless_edit inv active arr absent
  · intro sink pos
    rcases reader sink pos with prior | ⟨r,c,bytes,seen,who,made,fd,opened,empty⟩
    · obtain ⟨r,origin⟩ := src.reader i q active.2 sink prior
      obtain ⟨z,mem,args,bytes,found⟩ := origin.birth
      exact ⟨r,⟨z,win ▸ List.mem_append_left _ mem,args,bytes,found⟩⟩
    · exact ⟨r,⟨e,by simp [win],c,bytes,seen,who,made,fd,opened,empty⟩⟩
  · constructor
    · intro tid present
      rw [absent] at present
      cases present
    · intro _
      refine ⟨absent,?_⟩
      intro z member c seen who
      rw [win] at member
      rcases List.mem_append.mp member with old | last
      · exact unsampled_no_fork inv machines active time z old c seen who
      · obtain rfl := List.mem_singleton.mp last
        exact noFork c seen who
    · intro failed good
      obtain ⟨_,z,mem,rest⟩ := old.forkFailed (parent ▸ failed) (setup good)
      exact ⟨absent,z,win ▸ List.mem_append_left _ mem,rest⟩
    · intro n recorded
      obtain ⟨tid,present,_⟩ := old.kill n (kill ▸ recorded)
      rw [child] at present
      cases present

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
