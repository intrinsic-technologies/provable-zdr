import ProvableZdr.Gate.Contracts.Reply.MonitorWindow

/-! The monitor half of the child-outcome facts, on the attempt's edges split at
its fork: no PID-1 kill or wait4 before the fork, at most one completed PID-1
kill after it, and no second completed PID-1 fork after it.

Hypothesis `later`: no later attempt begins before this attempt's recorded end.
`feed` can drop a finish it records when a pipelined REQ starts the next attempt
in the same step; then `attemptEdges` runs past the next attempt's begin. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (attemptEdges_getElem)

/-- Kernel premise: a PID-1 wait4 that blocks completes, as a PID-1 wait4 edge with a
result, before PID 1 completes any other call. -/
def Pid1WaitCompletes (h : List Edge) : Prop :=
  ∀ (K F : Nat) (x y : Edge) (c d : Call), K < F → h[K]? = some x → h[F]? = some y → x.call = some c →
    y.call = some d → c.tid = pid1 → d.tid = pid1 → c.nr = 61 → c.result = none → d.result.isSome = true →
    ∃ K' z c', K < K' ∧ K' ≤ F ∧ h[K']? = some z ∧ z.call = some c' ∧ c'.tid = pid1 ∧ c'.nr = 61 ∧
      c'.result.isSome = true

/-- No later attempt begins before attempt `q`'s recorded end. -/
def NoEarlierNext (h : List Edge) (idx : Nat) (q : Attempt) : Prop :=
  ∀ j q', idx < j → (cutMon h).attempts[j]? = some q' → q.finishAt.getD h.length ≤ q'.beginAt

theorem pos_of {h : List Edge} {q : Attempt} {t : Nat} {x : Edge}
    (hx : (attemptEdges ⟨h, none⟩ q)[t]? = some x) :
    q.beginAt + 1 + t ≤ q.finishAt.getD h.length ∧ h[q.beginAt + 1 + t]? = some x := by
  rw [attemptEdges_getElem] at hx
  split at hx
  · exact ⟨‹_›, hx⟩
  · cases hx

theorem win_of_edge {h : List Edge} {idx : Nat} {q : Attempt} {t : Nat} {x : Edge}
    (recd : (cutMon h).attempts[idx]? = some q) (later : NoEarlierNext h idx q)
    (hx : (attemptEdges ⟨h, none⟩ q)[t]? = some x) : Win h idx q (q.beginAt + 1 + t) := by
  obtain ⟨le, hk⟩ := pos_of hx
  have lt := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨recd, by omega, by omega, fun f hf => ?_, fun j q' lj hq' => Nat.le_trans le (later j q' lj hq')⟩
  rw [hf] at le; exact le

theorem two_kills {h : List Edge} {idx : Nat} {q : Attempt} {K K' : Nat} {x x' : Edge} {c c' : Call} {r : Int}
    (valid : (cutMon h).valid = true) (w : Win h idx q K) (w' : Win h idx q K') (lt : K < K')
    (hx : h[K]? = some x) (hx' : h[K']? = some x') (hc : x.call = some c) (hc' : x'.call = some c')
    (who : c.tid = pid1) (who' : c'.tid = pid1) (n : c.nr = 62) (n' : c'.nr = 62)
    (hr : c.result = some r) : False := by
  obtain ⟨_, _, _, _, after⟩ := win_kill w valid hx hc who n
  obtain ⟨q1, h1, k1⟩ := after r hr
  obtain ⟨q2, h2, k2⟩ := kill_keep (steps_mono h (show K + 1 ≤ K' by omega)) h1 (by rw [k1]; rfl)
  obtain ⟨qa, hqa, kn, _⟩ := win_kill w' valid hx' hc' who' n'
  rw [hqa] at h2; cases h2
  rw [kn, k1] at k2; cases k2

/-- `uniqueKill` of `ForkFacts`. -/
theorem fork_unique_kill {h : List Edge} {idx : Nat} {q : Attempt} {prior suffix : List Edge} {fork : Edge}
    (valid : (cutMon h).valid = true) (recd : (cutMon h).attempts[idx]? = some q)
    (later : NoEarlierNext h idx q) (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix) :
    ∀ (j j' : Nat) (x x' : Edge) (c c' : Call) (r r' : Int), suffix[j]? = some x → suffix[j']? = some x' →
      x.call = some c → x'.call = some c' → c.tid = pid1 → c'.tid = pid1 → c.nr = 62 → c'.nr = 62 →
      c.result = some r → c'.result = some r' → j = j' := by
  intro j j' x x' c c' r r' hj hj' hc hc' who who' n n' hr hr'
  have at_ : ∀ {j x}, suffix[j]? = some x → (attemptEdges ⟨h, none⟩ q)[prior.length + 1 + j]? = some x := by
    intro j x hj
    rw [split, List.getElem?_append_right (by omega), show prior.length + 1 + j - prior.length = j + 1 by omega]
    exact hj
  have p := at_ hj
  have p' := at_ hj'
  have w := win_of_edge recd later p
  have w' := win_of_edge recd later p'
  have e := (pos_of p).2
  have e' := (pos_of p').2
  rcases Nat.lt_trichotomy j j' with lt | eq | gt
  · exact (two_kills valid w w' (by omega) e e' hc hc' who who' n n' hr).elim
  · exact eq
  · exact (two_kills valid w' w (by omega) e' e hc' hc who' who n' n hr').elim

/-- `beforeFork` of `ForkFacts`. -/
theorem fork_before {h : List Edge} {idx : Nat} {q : Attempt} {prior suffix : List Edge} {fork : Edge}
    {c : Call} {n : Int}
    (completes : Pid1WaitCompletes h)
    (valid : (cutMon h).valid = true) (recd : (cutMon h).attempts[idx]? = some q)
    (later : NoEarlierNext h idx q) (split : attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (nr : c.nr = 57) (res : c.result = some n) :
    ∀ e ∈ prior, ∀ c : Call, e.call = some c → c.tid = pid1 → c.nr ≠ 61 ∧ c.nr ≠ 62 := by
  have hF : (attemptEdges ⟨h, none⟩ q)[prior.length]? = some fork := by rw [split]; simp
  have wF := win_of_edge recd later hF
  have eF := (pos_of hF).2
  obtain ⟨⟨qa, hqa, cn⟩, nd, _, _⟩ := win_fork wF valid eF call who nr res
  have core : ∀ K x d, q.beginAt < K → K < q.beginAt + 1 + prior.length → h[K]? = some x → x.call = some d →
      d.tid = pid1 → (d.nr = 62 ∨ (d.nr = 61 ∧ d.result.isSome = true)) → False := by
    intro K x d lo lt hx hd dw hk
    have wK : Win h idx q K := wF.down lo (by omega)
    have st := steps_mono h (show K ≤ q.beginAt + 1 + prior.length by omega)
    have nochild : ∀ qk, (monK h K).attempts[idx]? = some qk → qk.child.isSome = true → False := by
      intro qk hqk cs
      obtain ⟨q', hq', ce⟩ := child_keep st hqk cs
      rw [hqa] at hq'; cases hq'
      rw [cn] at ce; rw [← ce] at cs; cases cs
    rcases hk with k62 | ⟨k61, hr⟩
    · obtain ⟨qk, hqk, _, cs, _⟩ := win_kill wK valid hx hd dw k62
      exact nochild qk hqk cs
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hr
      obtain ⟨nonneg, neg⟩ := win_wait wK valid hx hd dw k61 hm
      by_cases hz : 0 ≤ m
      · obtain ⟨qk, hqk, cs⟩ := nonneg hz
        exact nochild qk hqk cs
      · exact nd (done_mono h (show K + 1 ≤ q.beginAt + 1 + prior.length by omega) (neg (by omega)))
  intro e mem c' hc' who'
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp mem
  have tl : t < prior.length := (List.getElem?_eq_some_iff.mp ht).1
  have hx : (attemptEdges ⟨h, none⟩ q)[t]? = some e := by rw [split, List.getElem?_append_left tl]; exact ht
  have hK := (pos_of hx).2
  refine ⟨fun n61 => ?_, fun n62 => core _ e c' (by omega) (by omega) hK hc' who' (.inl n62)⟩
  cases hr : c'.result with
  | some m => exact core _ e c' (by omega) (by omega) hK hc' who' (.inr ⟨n61, by rw [hr]; rfl⟩)
  | none =>
    obtain ⟨K', z, d, lo', le', hz, hd, dw, dn, ds⟩ :=
      completes _ _ _ _ _ _ (by omega) hK eF hc' call who' who n61 hr (by rw [res]; rfl)
    have ne : K' ≠ q.beginAt + 1 + prior.length := by
      intro eq
      rw [eq, eF] at hz; cases hz
      rw [call] at hd; cases hd
      omega
    exact core K' z d (by omega) (by omega) hz hd dw (.inr ⟨dn, ds⟩)

end ProvableZdr.Gate.Contracts.Reply
