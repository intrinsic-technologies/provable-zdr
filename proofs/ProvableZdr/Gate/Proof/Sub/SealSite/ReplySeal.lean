import ProvableZdr.Gate.Contracts.Attempt
import ProvableZdr.Gate.Contracts.Reply.MonitorFinish
import ProvableZdr.Gate.Contracts.Reply.SessionAuth
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor
import ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame

/-! The emitted frame of an attempt is the reference seal of its record, on a whole trace.

`ReplyFrame` keeps `Seal` across one monitor edge. Here the invariant is carried along the trace:

* `keys_at_cut`: the keys of a serving session at any cut are the received LOAD keys;
* `once_of_outcome`: no second wait4 returns the recorded child. The first reap removes the
  child from the process table (`ChildOutcome`, one direction of its table clause) and a
  successful wait4 needs it there (`WaitReapStep`);
* `reply_frame`: the frame of an emitting attempt is `sealRep` of its record under those keys.

A wait4 that reaps and then fails its status copy-out returns an error: the monitor then records
`waitFailed` only, and `waited` keeps its value. Such an edge is not a `Reaps` edge and
`once_of_outcome` does not meet it. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Gate.Contracts.Reply (cls cutMon monK monK_snoc monK_all monK_pos steps_mono readsOf
  received_frames foldl_append_from monInv_all inputs_of_serving LoadKeyLink observe_c)

/-! ### Keys at a cut -/

theorem readsOf_append (m : Model) (a b : List Edge) : readsOf m (a ++ b) = readsOf m a ++ readsOf m b := by
  unfold readsOf
  rw [List.filterMap_append, List.foldl_append, foldl_append_from]

/-- The received LOAD keys, as a predicate on the session's keys. -/
def Loaded (tr : Trace) (keys : Keys) : Prop :=
  ∃ kw rest, loadKeys (received installed tr) = some (kw, keys, rest)

/-- A serving session holds the received LOAD keys, at every cut of the trace. -/
theorem keys_at_cut {tr : Trace} (link : LoadKeyLink tr) {k : Nat} {keys : Keys} {i : Nat}
    (serving : cls (monK tr.edges k).session.phase = .serving keys i) : Loaded tr keys := by
  obtain ⟨g, pinv, wit⟩ := (monInv_all (tr.edges.take k)).1
  rcases pinv with done | ⟨cs, recs, stage⟩
  · rw [serving] at done; cases done
  rw [serving] at stage
  have frames : (received installed tr).frames =
      cs ++ records ((monK tr.edges k).session.pending ++ readsOf installed (tr.edges.drop k)) := by
    rw [received_frames, ← recs, ← readsOf_append, List.take_append_drop]
  have whole : ∀ pre tail, tr.edges.take k = pre ++ tail → tr.edges = pre ++ (tail ++ tr.edges.drop k) := by
    intro pre tail sp
    rw [← List.append_assoc, ← sp, List.take_append_drop]
  have key : ∀ sk, g = some sk → Spec.Gate.sk (received installed tr) = some sk := by
    intro sk hk
    obtain ⟨pre, tail, sp, at_⟩ := wit sk hk
    exact (link pre _ sk (whole pre tail sp) at_).1
  have doc : ∃ raw d, (received installed tr).nsm.head? = some raw ∧ document raw = some d := by
    cases hg : g with
    | none =>
      obtain ⟨kw, cs2, cs4, w, ⟨_, _, _, sk, ghost, _⟩, _⟩ := stage
      rw [hg] at ghost; cases ghost
    | some sk =>
      obtain ⟨pre, tail, sp, at_⟩ := wit sk hg
      exact (link pre _ sk (whole pre tail sp) at_).2
  obtain ⟨kw, rest, _, _, _, l, _, _⟩ := inputs_of_serving stage frames key doc
  exact ⟨kw, rest, l⟩

/-! ### The invariant along the trace -/

/-- `Seal` at every cut, given that no edge reaps the recorded child a second time. -/
theorem seal_at {tr : Trace} {i : Nat} (link : LoadKeyLink tr)
    (once : ∀ k e, tr.edges[k]? = some e → Once i (monK tr.edges k) e) :
    ∀ k, k ≤ tr.edges.length → Seal (Loaded tr) i (monK tr.edges k) := by
  intro k
  induction k with
  | zero => intro _; exact empty_seal
  | succ k ih =>
    intro le
    have he : tr.edges[k]? = some tr.edges[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨att, act, ses, -⟩ := monK_snoc he
    refine Seal.congr (Seal.observe (ih (by omega)) ?_ ?_ (once k _ he)) att act ses
    · exact monitor_inv installed ⟨tr.edges.take k, none⟩
    · intro keys j r f _ ph
      exact keys_at_cut link (k := k) (i := j) (by rw [ph]; rfl)

/-- The frame of an emitting attempt is the reference seal of its record under the LOAD keys. -/
theorem reply_frame {tr : Trace} {i : Nat} {q : Attempt} {f : Frame} {bytes : ByteArray}
    (link : LoadKeyLink tr) (once : ∀ k e, tr.edges[k]? = some e → Once i (monK tr.edges k) e)
    (index : (monitor installed tr).attempts[i]? = some q) (emitted : q.emittedReply = some (f, bytes)) :
    ∃ kw keys rest, loadKeys (received installed tr) = some (kw, keys, rest) ∧
      sealRep keys i (frameOf (ending q) q.output) = some f := by
  have s := seal_at link once tr.edges.length (Nat.le_refl _)
  rw [monK_all] at s
  obtain ⟨keys, ⟨kw, rest, l⟩, frozen⟩ := s.emitted q f bytes index emitted
  exact ⟨kw, keys, rest, l, frozen.sealed⟩

/-- The two parts of a successful reply seal. -/
theorem sealRep_some {keys : Keys} {i : Nat} {m : ByteArray} {f : Frame} (h : sealRep keys i m = some f) :
    ∃ ct, Hpke.gcmSeal keys.rep (nonce 0 i) repAAD m = some ct ∧ f = ⟨0x82, Hpke.be 8 i ++ ct⟩ := by
  by_cases ok : i < 2^64 ∧ m.size = frameSize
  · obtain ⟨hi, hm⟩ := ok
    cases hs : Hpke.gcmSeal keys.rep (nonce 0 i) repAAD m <;>
      simp [sealRep, hi, hm, hs, guard, pure, bind, Option.bind] at h
    exact ⟨_, rfl, h.symm⟩
  · simp [sealRep, Bool.and_eq_true, ok, guard, failure, Alternative.failure, bind, Option.bind] at h

/-! ### No second reap of the recorded child -/

/-- A finish recorded for attempt `idx` at or after a cut at which it was active is not before
that cut. -/
theorem finish_after_active {h : List Edge} {idx k : Nat} (act : (monK h k).active = some idx) :
    ∀ n, k ≤ n → n ≤ h.length → ∀ q f, (monK h n).attempts[idx]? = some q → q.finishAt = some f → k ≤ f := by
  intro n
  induction n with
  | zero => intro kn _ _ _ _ _; omega
  | succ n ih =>
    intro kn nle q f hq hf
    rcases Nat.lt_or_ge n k with lt | ge
    · obtain rfl : k = n + 1 := by omega
      have open_ := (recAt_monitor installed ⟨h.take (n + 1), none⟩).1.open_ idx q act hq
      rw [open_] at hf; cases hf
    · have he : h[n]? = some h[n] := List.getElem?_eq_getElem (by omega)
      obtain ⟨att, -⟩ := monK_snoc he
      rcases (observe_c installed (monK h n) h[n]).2.1 idx q (by rw [← att]; exact hq) f hf with
        ⟨q0, h0, f0⟩ | ⟨fp, _⟩
      · exact ih ge (by omega) q0 f h0 f0
      · rw [monK_pos (by omega)] at fp; omega

set_option maxHeartbeats 1000000 in
/-- Once the wait status of the active attempt is recorded, no PID-1 wait4 returns its child
again. Uses `ChildOutcome` for the emitting attempt: after a reaping edge the child is not in the
process table. -/
theorem once_of_outcome {b : BootInput} {tr : Trace} {i : Nat} {q : Attempt} {f : Frame} {bytes : ByteArray}
    (boot : BootOk installed gateElf b)
    (execution : ∃ s ds, sBoot installed gateElf b = some s ∧ tr = trace s ds)
    (permitted : PermittedCalls installed tr.edges)
    (childP : ChildOutcome installed) (reap : WaitReapStep)
    (index : (monitor installed tr).attempts[i]? = some q) (emitted : q.emittedReply = some (f, bytes))
    {k : Nat} {e : Edge} (he : tr.edges[k]? = some e) : Once i (monK tr.edges k) e := by
  intro qk tid c act found waitedSome child call who nr res arg1 arg3
  obtain ⟨s0, ds, loaded, rfl⟩ := execution
  have klt : k < (trace s0 ds).edges.length := (List.getElem?_eq_some_iff.mp he).1
  have index' : (cutMon (trace s0 ds).edges).attempts[i]? = some q := index
  -- the final record of the attempt keeps the begin and the child
  have steps := steps_mono (trace s0 ds).edges (Nat.le_of_lt klt)
  rw [monK_all] at steps
  obtain ⟨q', hq', ⟨beg, keepChild, _⟩, _⟩ := steps.2.1 i qk found
  obtain rfl : q = q' := Option.some.inj (index'.symm.trans hq')
  have childF : q.child = some tid := by rw [keepChild (by simp [child]), child]
  have finK : ∀ f', q.finishAt = some f' → k ≤ f' := fun f' hf =>
    finish_after_active act _ (Nat.le_of_lt klt) (Nat.le_refl _) q f' (by rw [monK_all]; exact index') hf
  -- the earlier reap, from the record at this cut
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp waitedSome
  have wit := (recAt_monitor installed ⟨(trace s0 ds).edges.take k, none⟩).1.wit i qk found
  obtain ⟨W, x, cW, _, tid', loW, _, _, atW, callW, whoW, nrW, childW, resW, _⟩ := wit.waited st hst
  obtain rfl : tid = tid' := Option.some.inj (child.symm.trans childW)
  have atW' : (trace s0 ds).edges[W]? = some x ∧ W < k := by
    have atW2 : ((trace s0 ds).edges.take k)[W]? = some x := atW
    rw [List.getElem?_take] at atW2
    split at atW2
    · exact ⟨atW2, ‹_›⟩
    · cases atW2
  obtain ⟨atW, Wk⟩ := atW'
  -- the status pipe of the final record, and the child's outcome
  obtain ⟨good, sent⟩ := emitted_good index emitted
  obtain ⟨⟨_, _, _, _, _, markerSome, _⟩, _⟩ := good.1 sent (by simp [childF])
  obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.mp markerSome
  obtain ⟨status, hstatus⟩ := Option.isSome_iff_exists.mp
    (((recAt_monitor installed (trace s0 ds)).1.wit i q index).marker m0 hm0)
  have full : BootPrefix installed (trace s0 ds).edges (stateAfter s0 (trace s0 ds).edges) :=
    ⟨b, s0, ds, (trace s0 ds).edges.length, boot, loaded, by simp, rfl⟩
  obtain ⟨prior, fork, suffix, cF, split, forkCall, forkTid, forkNr, forkRes, big, small, fresh, priorQuiet,
    oneKill, life, sites, outcome⟩ := childP full permitted i q tid status index sent childF hstatus
  change attemptEdges (trace s0 ds) q = _ at split
  -- positions on the attempt's edges
  have inAtt : ∀ (K : Nat) (y : Edge), q.beginAt < K → K ≤ k → (trace s0 ds).edges[K]? = some y →
      (attemptEdges (trace s0 ds) q)[K - q.beginAt - 1]? = some y := by
    intro K y lo le hy
    have Klt : K < (trace s0 ds).edges.length := (List.getElem?_eq_some_iff.mp hy).1
    have cond : q.beginAt + 1 + (K - q.beginAt - 1) ≤ q.finishAt.getD (trace s0 ds).edges.length := by
      cases hf : q.finishAt with
      | none => simp only [Option.getD_none]; omega
      | some f' => have := finK f' hf; simp only [Option.getD_some]; omega
    rw [attemptEdges_getElem]
    simp only [cond, ↓reduceIte]
    rw [show q.beginAt + 1 + (K - q.beginAt - 1) = K by omega]
    exact hy
  have eFS : ∀ j, (attemptEdges (trace s0 ds) q)[prior.length + j]? = (fork :: suffix)[j]? := by
    intro j
    rw [split, List.getElem?_append_right (by omega), show prior.length + j - prior.length = j by omega]
  have afterFork : ∀ (n : Nat) (y : Edge) (d : Call), (attemptEdges (trace s0 ds) q)[n]? = some y →
      y.call = some d → d.tid = pid1 → d.nr = 61 →
      ∃ z, n = prior.length + 1 + z ∧ (fork :: suffix)[z + 1]? = some y := by
    intro n y d en cy wy ny
    rcases Nat.lt_trichotomy n prior.length with lt | eq | gt
    · exfalso
      rw [split, List.getElem?_append_left lt] at en
      exact (priorQuiet y (List.mem_of_getElem? en) d cy wy).1 ny
    · exfalso
      subst eq
      have atFork : (attemptEdges (trace s0 ds) q)[prior.length]? = some fork := by rw [split]; simp
      rw [atFork] at en; cases en
      rw [forkCall] at cy; cases cy
      omega
    · refine ⟨n - prior.length - 1, by omega, ?_⟩
      rw [← eFS, show prior.length + (n - prior.length - 1 + 1) = n by omega]
      exact en
  have absFS : ∀ j y, (fork :: suffix)[j]? = some y →
      (trace s0 ds).edges[q.beginAt + 1 + (prior.length + j)]? = some y := by
    intro j y hy
    rw [← eFS] at hy
    exact (attemptEdges_get hy).2
  obtain ⟨zW, pW, sW⟩ := afterFork _ x cW (inAtt W x (by omega) (by omega) atW) callW whoW nrW
  obtain ⟨zk, pk, sk⟩ := afterFork _ e c (inAtt k e (by omega) (Nat.le_refl _) he) call who nr
  -- the edge before this one, and the table after it
  have zlt : zk + 1 < (fork :: suffix).length := (List.getElem?_eq_some_iff.mp sk).1
  obtain ⟨prev, hprev⟩ : ∃ p, (fork :: suffix)[zk]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have chain : e.before = prev.after :=
    trace_chain (absFS zk prev hprev)
      (by rw [show q.beginAt + 1 + (prior.length + zk) + 1 = k by omega]; exact he)
  have sk' : suffix[zk]? = some e := by simpa using sk
  have inSuffix : e ∈ suffix := List.mem_of_getElem? sk'
  obtain ⟨p, es, procK, _, _⟩ := reap e c tid (trace_step (List.mem_of_getElem? he)) call who nr res big small
    arg1 arg3 (sites e inSuffix c call who nr)
  have alive : (prev.after.external.process? tid.toProcessId).isSome = true := by
    rw [← chain, procK]; rfl
  exact (life zk prev hprev).mp alive (zW + 1) x (by omega) sW ⟨cW, callW, whoW, nrW, resW⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.ReplyFrame
