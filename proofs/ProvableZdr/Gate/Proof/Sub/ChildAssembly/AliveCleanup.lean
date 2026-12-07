import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.ChildLifetime
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Contracts.Launch.ExecPipes
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # PID 1 keeps its read end while the active attempt's child lives

The `Sub.KfFields.SinkHeld.Pid1ReadsAfterTurn` asks for PID 1's readable descriptor on the
active attempt's output pipe after an edge on which that attempt's child is outstanding and still
has a task after the edge. `Sub.ChildReadEnds.readEndsWhileChild` (`Sub/ChildReadEnds/ReadEndsChild.lean`,
window `LoadWords.ChildWindowAt`) carries PID 1's read ends from the fork through the window:
every edge after the fork on which the child is outstanding, has a task,
and its attempt is active with the same pipes. So the guard of the agreed bridge, "PID 1 has executed
a reader-close since the fork" (`¬ NoReaderClose`), is excluded on that window, and the bridge is the
window itself:

* `aliveWindow_of`: with the child alive at the target, every edge after the attempt's fork, up to
  and including the current one, has the child outstanding before it and a task at its source.
  It reads the attempt at the target (`inv'`): the attempt's fork (`AttemptProcesses.child`) and no
  later PID-1 `fork` in the attempt (`Launch.attempt_fork_window`). Outstanding then follows along
  the fork-free suffix (`outstanding_suffix`), and a task gone after a suffix edge would stay gone
  to the target (`ChildLifetime.gone`). The fork's own target holds the task by the child track's
  birth (`ChildTrack.Birth`), which is the attempt's fork: an earlier birth would make the child
  outstanding where the attempt has none, and a later one is a fork in the suffix.
* `pid1ReadsAfterTurn_of`: the statement from the window and the carried read ends,
  taken here as the premise `ReadEndsWhileChild`.

Everything is used inside the history induction: it takes the source facts and the target
invariant as arguments and its import closure avoids `Machine/Invariant.lean`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace AliveCleanupProof

/-- No PID-1 `fork` completes on the edge. -/
def NoFork (x : Edge) : Prop :=
  ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False

/-- Off a PID-1 `fork`, the outstanding child stays or is collected. -/
theorem childAfter_noFork {o : Option Tid} {x : Edge} (nf : NoFork x) :
    childAfter o x = o ∨ childAfter o x = none := by
  unfold childAfter
  cases hc : x.call with
  | none => exact .inl rfl
  | some c =>
    simp only
    by_cases who : c.tid = pid1
    · simp only [who, ne_eq, not_true_eq_false, ite_false]
      split
      · rename_i n nr res
        exact (nf c n hc who nr res).elim
      · split
        · split
          · exact .inr rfl
          · exact .inl rfl
        · exact .inr rfl
      · exact .inl rfl
    · simp [who]

/-- With no PID-1 `fork`, no child stays no child. -/
theorem none_stays : ∀ (xs ys : List Edge), (∀ x ∈ xs, NoFork x) → outstandingChild ys = none →
    outstandingChild (ys ++ xs) = none
  | [], ys, _, none_ => by simpa using none_
  | x :: xs, ys, nf, none_ => by
    rw [show ys ++ x :: xs = (ys ++ [x]) ++ xs by simp]
    apply none_stays xs _ (fun y hy => nf y (by simp [hy]))
    rw [outstandingChild_snoc, none_]
    rcases childAfter_noFork (o := none) (nf x (by simp)) with same | gone <;> assumption

/-- An outstanding child is the unwaited child of the monitor's active attempt. -/
theorem active_of_outstanding {h : List Edge} {tid : Tid} (valid : (monAt installed h).valid = true)
    (current : outstandingChild h = some tid) :
    ∃ i q, (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
      q.child = some tid ∧ q.waited = none := by
  rw [Launch.outstandingChild_eq_active installed h valid] at current
  unfold Launch.activeChild at current
  cases act : (monAt installed h).active with
  | none => simp [act] at current
  | some i =>
    cases att : (monAt installed h).attempts[i]? with
    | none => simp [act, att] at current
    | some q =>
      simp only [act, att, Option.bind_some] at current
      by_cases done : q.waited.isSome = true
      · simp [done] at current
      · simp only [done, Bool.false_eq_true, ite_false] at current
        exact ⟨i, q, rfl, att, current, Option.not_isSome_iff_eq_none.mp done⟩

/-- A cut where the monitor's active attempt has no child has no outstanding child. -/
theorem none_of_childless {h : List Edge} {i : Nat} {q : Attempt}
    (valid : (monAt installed h).valid = true) (act : (monAt installed h).active = some i)
    (get : (monAt installed h).attempts[i]? = some q) (none_ : q.child = none) :
    outstandingChild h = none := by
  rw [Launch.outstandingChild_eq_active installed h valid]
  simp [Launch.activeChild, act, get, none_]

/-- Cutting a history after a split edge. -/
theorem take_cut {pre tail : List Edge} {f : Edge} (j : Nat) :
    (pre ++ f :: tail).take (pre.length + 1 + j) = (pre ++ [f]) ++ tail.take j := by
  rw [show pre ++ f :: tail = (pre ++ [f]) ++ tail by simp,
    show pre.length + 1 + j = (pre ++ [f]).length + j by simp, List.take_length_add_append]

/-- An edge at index at least `a` is in the history after `a` edges. -/
theorem mem_drop_of_getElem {l : List Edge} {a n : Nat} {x : Edge} (le : a ≤ n)
    (get : l[n]? = some x) : x ∈ l.drop a := by
  apply List.mem_of_getElem? (i := n - a)
  rw [List.getElem?_drop, Nat.add_sub_cancel' le]; exact get

end AliveCleanupProof

open AliveCleanupProof in
/-- **The window, at the edge's target.** Under the hypotheses of `Pid1ReadsAfterTurn`
that concern the child: the PID-1 fork returning `tid` is the edge at index `k` of `h ++ [e]`; at its
source the attempt `i` is active with the pipes of `q` (which has a marker pipe); and every edge
after `k` has the child outstanding before it, a task at its source, and attempt `i` active before
it with the pipes of `q`. These are the fork and window arguments of
`readEndsWhileChild` (`LoadWords.ChildWindowAt`). -/
theorem aliveWindowPrefixWithBirth {h s suffix u v i q tid} (short : suffix.length ≤ 1) (src : SourceFacts h s)
    (inv' : Invariant installed (h ++ suffix) u v)
    (act : (monAt installed h).active = some i) (get : (monAt installed h).attempts[i]? = some q)
    (outstanding : outstandingChild h = some tid) (alive : ∃ t, u.external.task? tid = some t) :
    ∃ k fork qk, (∃ p, Extra.ChildTrack.Birth ((h ++ suffix).take k) fork tid p ∧ q.pipes[1]? = some p.output) ∧ (h ++ suffix)[k]? = some fork ∧
      (∃ args, fork.call = some ⟨pid1, 57, args, some (Int.ofNat tid.val)⟩) ∧ 0 < tid.val ∧
      (monAt installed ((h ++ suffix).take k)).active = some i ∧
      (monAt installed ((h ++ suffix).take k)).attempts[i]? = some qk ∧
      qk.pipes = q.pipes ∧ (∃ status, q.pipes[2]? = some status) ∧
      ∀ {n x}, k < n → (h ++ suffix)[n]? = some x →
        outstandingChild ((h ++ suffix).take n) = some tid ∧
          (∃ t, x.before.external.task? tid = some t) ∧
          ∃ qn, (monAt installed ((h ++ suffix).take n)).active = some i ∧
            (monAt installed ((h ++ suffix).take n)).attempts[i]? = some qn ∧
            qn.pipes = q.pipes := by
  -- The child track at the source: its birth and the cuts where it is outstanding.
  obtain ⟨pre, f, tail, p, -, split, birth, live, -⟩ := src.extra.childTrack.2 tid outstanding
  have born := birth
  dsimp only [Extra.ChildTrack.Birth] at birth
  obtain ⟨-, big, ⟨fargs, fcall⟩, ⟨-, -, -, ftask, fat, -⟩, ⟨qb, bact, bget, -, -, bout, bstatus⟩, -⟩ :=
    birth
  obtain ⟨ut, uat⟩ := alive
  generalize hH : h ++ suffix = H at inv' ⊢
  have hlen : h.length = pre.length + 1 + tail.length := by rw [split]; simp; omega
  have Hlen : H.length ≤ h.length + 1 := by rw [← hH,List.length_append]; omega
  have baseLen : h.length ≤ H.length := by rw [← hH,List.length_append]; omega
  have Htake : ∀ n ≤ h.length, H.take n = h.take n := by
    intro n le; rw [← hH, List.take_append_of_le_length le]
  have Hget : ∀ n < h.length, H[n]? = h[n]? := by
    intro n lt; rw [← hH, List.getElem?_append_left lt]
  have fAt : H[pre.length]? = some f := by rw [Hget _ (by omega), split]; simp
  have liveH : ∀ n, pre.length < n → n ≤ h.length → outstandingChild (H.take n) = some tid := by
    intro n lo hi
    obtain ⟨j, rfl⟩ : ∃ j, n = pre.length + 1 + j := ⟨n - pre.length - 1, by omega⟩
    rw [Htake _ hi, split, take_cut]
    exact live j (by omega)
  have cutF : H.take (pre.length + 1) = pre ++ [f] := by
    rw [Htake _ (by omega), split, ← Nat.add_zero (pre.length + 1), take_cut]; simp
  -- The child is outstanding at the target, as the only task besides PID 1.
  have outH : outstandingChild H = some tid := by
    rcases inv'.endpoint.refined.lifetime.domain.task tid
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some uat)) with one | two
    · have same : tid.val = 1 := congrArg Tid.val one
      omega
    · exact two.symm
  -- The active attempt at the target, and its fork.
  have validH : (monAt installed H).valid = true := inv'.endpoint.monitor
  obtain ⟨i', q', act', get', child', -⟩ := active_of_outstanding validH outH
  have quiet := Launch.send82Quiet_of_invariant inv'
  have open' : q'.finishAt = none :=
    ((Launch.strictWindowInv_monAt installed H (fun k lt => quiet k (Nat.le_of_lt lt))).win.open_iff i' q'
      get').mpr act'
  have edgesEq : attemptEdges (history H) q' = H.drop (q'.beginAt + 1) := by
    show (H.take ((q'.finishAt.getD H.length) + 1)).drop (q'.beginAt + 1) = _
    rw [open', Option.getD_none, List.take_of_length_le (by omega)]
  obtain ⟨-, -, fork, forkMem, c, ccall, cwho, cnr, cres⟩ :=
    (inv'.endpoint.refined.attempts.processes i' q' get').child tid child'
  obtain ⟨prior, suffix, cut⟩ := List.append_of_mem forkMem
  obtain ⟨-, -, -, noFork, window, childless, keep⟩ :=
    Launch.attempt_fork_window installed (history H) validH (fun k lt => quiet k (Nat.le_of_lt lt)) get' cut
      ccall cwho cnr cres (by omega)
  have dropEq : H.drop (q'.beginAt + 1) = prior ++ fork :: suffix := edgesEq.symm.trans cut
  have dropK : H.drop (q'.beginAt + 1 + prior.length) = fork :: suffix := by
    rw [← List.drop_drop, dropEq, List.drop_left]
  have dropSuffix : H.drop (q'.beginAt + 1 + prior.length + 1) = suffix := by
    rw [← List.drop_drop, dropK]; rfl
  have total : q'.beginAt + 1 + (prior.length + 1 + suffix.length) = H.length := by
    have := congrArg List.length dropEq
    simp only [List.length_drop, List.length_append, List.length_cons] at this
    omega
  -- The child track's birth is the attempt's fork.
  have preEq : pre.length = q'.beginAt + 1 + prior.length := by
    rcases Nat.lt_trichotomy pre.length (q'.beginAt + 1 + prior.length) with lt | eq | gt
    · exfalso
      have out := liveH _ lt (by omega)
      have actK : (monAt installed (H.take (q'.beginAt + 1 + prior.length))).active = some i' :=
        (window prior.length (by omega)).1
      obtain ⟨qk, getK, noneK⟩ := childless prior.length (Nat.le_refl _)
      have validK : (monAt installed (H.take (q'.beginAt + 1 + prior.length))).valid = true :=
        Launch.monAt_valid_prefix installed _ (H.drop (q'.beginAt + 1 + prior.length))
          (by rw [List.take_append_drop]; exact validH)
      rw [none_of_childless validK actK getK noneK] at out
      cases out
    · exact eq
    · exfalso
      have mem : f ∈ suffix := dropSuffix ▸ mem_drop_of_getElem (by omega) fAt
      exact noFork f mem _ _ fcall rfl rfl rfl
  -- The attempt at the source is the attempt at the target.
  have actH : (monAt installed (H.take (q'.beginAt + 1 + (h.length - (q'.beginAt + 1))))).active =
      some i' := by
    by_cases last : h.length = H.length
    · rw [show q'.beginAt + 1 + (h.length - (q'.beginAt + 1)) = H.length by omega,List.take_length]
      exact act'
    · exact (window _ (by omega)).1
  rw [show q'.beginAt + 1 + (h.length - (q'.beginAt + 1)) = h.length by omega, Htake _ (Nat.le_refl _),
    List.take_of_length_le (Nat.le_refl _), act] at actH
  cases actH
  obtain ⟨qk, getk, pipesk, -⟩ := keep (h.length - (q'.beginAt + 1 + prior.length + 1)) (by omega)
  have getk' : (monAt installed (H.take (q'.beginAt + 1 + prior.length + 1 +
      (h.length - (q'.beginAt + 1 + prior.length + 1))))).attempts[i]? = some qk := getk
  rw [show q'.beginAt + 1 + prior.length + 1 + (h.length - (q'.beginAt + 1 + prior.length + 1)) =
    h.length by omega, Htake _ (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _), get] at getk'
  cases getk'
  -- Its marker pipe, from the birth.
  have act1 : (monAt installed (H.take (q'.beginAt + 1 + (prior.length + 1)))).active = some i :=
    by
      by_cases last : q'.beginAt + 1 + (prior.length + 1) = H.length
      · rw [last,List.take_length]; exact act'
      · exact (window _ (by omega)).1
  obtain ⟨q1, get1, pipes1, -⟩ := keep 0 (by omega)
  have get1' : (monAt installed (H.take (q'.beginAt + 1 + prior.length + 1 + 0))).attempts[i]? =
      some q1 := get1
  rw [show q'.beginAt + 1 + (prior.length + 1) = pre.length + 1 by omega, cutF, bact] at act1
  rw [show q'.beginAt + 1 + prior.length + 1 + 0 = pre.length + 1 by omega, cutF] at get1'
  rw [Option.some.inj act1] at bget
  rw [bget] at get1'
  cases get1'
  -- The record at the fork's source has the same pipes: the fork edge is no `pipe2`
  -- (`Launch.StepEvo.active_evo`, adapted proved code from `Sub/ExecIsolation/ReadsAtFork.lean`).
  have evo := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.stepEvo_at) installed H validH
    (fun j lt => quiet j (Nat.le_of_lt lt)) (k := pre.length) (e := f) fAt
  have shape := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.monAt_take_succ) installed H (k := pre.length) (e := f) fAt
  have actK : (monAt installed (H.take (q'.beginAt + 1 + prior.length))).active = some i :=
    (window prior.length (by omega)).1
  obtain ⟨qK, getK, -⟩ := (window prior.length (by omega)).2
  have getK' : (monAt installed (H.take (q'.beginAt + 1 + prior.length))).attempts[i]? =
      some qK := getK
  rw [← preEq] at actK getK'
  obtain ⟨q2, at2, -, -, -, -, -, -, -, -, pipes2⟩ := evo.active_evo i qK actK getK'
  obtain ⟨q3, get3, pipes3, -⟩ := keep 0 (by omega)
  have get3' : (monAt installed (H.take (q'.beginAt + 1 + prior.length + 1 + 0))).attempts[i]? =
      some q3 := get3
  rw [show q'.beginAt + 1 + prior.length + 1 + 0 = pre.length + 1 by omega, shape] at get3'
  obtain rfl := Option.some.inj (at2.symm.trans get3')
  have pipesK : qK.pipes = q.pipes := by
    rcases pipes2 with eq | ⟨_, _, c', _, call', _, nr', _, _⟩
    · rw [← eq, pipes3, pipesk]
    · obtain rfl := Option.some.inj (fcall.symm.trans call')
      exact absurd nr' (by simp)
  have first : H.take pre.length = pre := by rw [Htake _ (by omega),split]; simp
  refine ⟨pre.length, f, qK, ⟨p,by change Extra.ChildTrack.Birth (H.take pre.length) f tid p; rw [first]; exact born,?_⟩, fAt, ⟨fargs, fcall⟩, by omega, actK, getK', pipesK, ⟨p.status, ?_⟩,
    fun {n x} lo xget => ?_⟩
  · rw [pipesk, ← pipes1]; exact bout
  · rw [pipesk, ← pipes1]; exact bstatus
  have nlt : n < H.length := by
    rcases Nat.lt_or_ge n H.length with lt | ge
    · exact lt
    · rw [List.getElem?_eq_none ge] at xget
      cases xget
  have actN : (monAt installed (H.take (q'.beginAt + 1 + (n - (q'.beginAt + 1))))).active =
      some i := (window _ (by omega)).1
  obtain ⟨qn, getn, pipesn, -⟩ := keep (n - (q'.beginAt + 1 + prior.length + 1)) (by omega)
  have getn' : (monAt installed (H.take (q'.beginAt + 1 + prior.length + 1 +
      (n - (q'.beginAt + 1 + prior.length + 1))))).attempts[i]? = some qn := getn
  rw [show q'.beginAt + 1 + (n - (q'.beginAt + 1)) = n by omega] at actN
  rw [show q'.beginAt + 1 + prior.length + 1 + (n - (q'.beginAt + 1 + prior.length + 1)) = n by
    omega] at getn'
  refine ⟨liveH n (by omega) (by omega), ?_, qn, actN, getn', by rw [pipesn, pipesk]⟩
  obtain ⟨y, yget⟩ : ∃ y, H[n - 1]? = some y := ⟨H[n - 1], List.getElem?_eq_getElem (by omega)⟩
  have adj : y.after = x.before :=
    ExecPipes.reached_adjacent inv'.reached yget (by rw [Nat.sub_add_cancel (by omega)]; exact xget)
  rw [← adj]
  by_cases atFork : n - 1 = pre.length
  · rw [atFork, fAt] at yget
    cases yget
    exact ⟨_, fat⟩
  · cases ytask : y.after.external.task? tid with
    | some t => exact ⟨t, rfl⟩
    | none =>
      exfalso
      have sub : ∀ z ∈ H.drop (n - 1), z ∈ suffix := by
        intro z zmem
        rw [← dropSuffix]
        rw [show n - 1 = (q'.beginAt + 1 + prior.length + 1) +
          (n - 1 - (q'.beginAt + 1 + prior.length + 1)) by omega, ← List.drop_drop] at zmem
        exact List.mem_of_mem_drop zmem
      have gone := inv'.endpoint.refined.lifetime.gone tid (n - 1) y outH yget
        (liveH (n - 1) (by omega) (by omega)) ytask
        (fun z zmem c' n' zc zwho znr zres => (noFork z (sub z zmem) c' n' zc zwho znr zres).elim)
      rw [gone] at uat
      cases uat

theorem aliveWindowWithBirth {h s d u es v i q tid} (src : SourceFacts h s)
    (inv' : Invariant installed (h ++ [Edge.mk s d u es]) u v)
    (act : (monAt installed h).active = some i) (get : (monAt installed h).attempts[i]? = some q)
    (outstanding : outstandingChild h = some tid) (alive : ∃ t, u.external.task? tid = some t) :
    ∃ k fork qk, (∃ p, Extra.ChildTrack.Birth ((h ++ [Edge.mk s d u es]).take k) fork tid p ∧ q.pipes[1]? = some p.output) ∧ (h ++ [Edge.mk s d u es])[k]? = some fork ∧
      (∃ args, fork.call = some ⟨pid1, 57, args, some (Int.ofNat tid.val)⟩) ∧ 0 < tid.val ∧
      (monAt installed ((h ++ [Edge.mk s d u es]).take k)).active = some i ∧
      (monAt installed ((h ++ [Edge.mk s d u es]).take k)).attempts[i]? = some qk ∧
      qk.pipes = q.pipes ∧ (∃ status, q.pipes[2]? = some status) ∧
      ∀ {n x}, k < n → (h ++ [Edge.mk s d u es])[n]? = some x →
        outstandingChild ((h ++ [Edge.mk s d u es]).take n) = some tid ∧
          (∃ t, x.before.external.task? tid = some t) ∧
          ∃ qn, (monAt installed ((h ++ [Edge.mk s d u es]).take n)).active = some i ∧
            (monAt installed ((h ++ [Edge.mk s d u es]).take n)).attempts[i]? = some qn ∧
            qn.pipes = q.pipes :=
  aliveWindowPrefixWithBirth (by simp) src inv' act get outstanding alive
