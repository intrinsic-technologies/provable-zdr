import ProvableZdr.Gate.Contracts.Reply.SessionAuth
import ProvableZdr.Gate.Contracts.Reply.SessionKey
import ProvableZdr.Gate.Contracts.Reply.ObserveShape

/-! The parse relation at every monitor cut, over the session reads of the
received stream; and, for every attempt, the serving parse stage at the
cut where it began. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Proof (installed RequestPath)

/-- The monitor at the cut after the edges `h`. -/
abbrev cutMon (h : List Edge) : Monitor := monitor installed ⟨h, none⟩

def readsOf (m : Model) (h : List Edge) : ByteArray := (h.filterMap (rxc m)).foldl (· ++ ·) .empty

theorem received_frames (m : Model) (tr : Trace) : (received m tr).frames = records (readsOf m tr.edges) := rfl

theorem foldl_append_from (xs : List ByteArray) (acc : ByteArray) :
    xs.foldl (· ++ ·) acc = acc ++ xs.foldl (· ++ ·) .empty := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, ih (.empty ++ x)]; simp [ByteArray.append_assoc]

theorem readsOf_snoc (m : Model) (h : List Edge) (e : Edge) :
    readsOf m (h ++ [e]) = readsOf m h ++ (rxc m e).getD .empty := by
  unfold readsOf
  rw [List.filterMap_append, List.foldl_append]
  cases hr : rxc m e <;> simp [hr]

/-- The LOAD key recorded along a list of steps. -/
def ghostAfter : Option ByteArray → Session → List Input → Option ByteArray
  | g, _, [] => g
  | g, s, i :: rest => ghostAfter (keyOf s.phase <|> g) (step s i) rest

theorem fold_inv {W g s} (inv : ParseInv W g s) (ins : List Input) :
    ParseInv (W ++ wiresOf ins) (ghostAfter g s ins) (ins.foldl step s) := by
  induction ins generalizing W g s with
  | nil => simpa [wiresOf, ghostAfter] using inv
  | cons i rest ih =>
    have := ih (step_inv inv i)
    simpa [wiresOf, ghostAfter, ByteArray.append_assoc] using this

theorem Shaped.take {ins} (sh : Shaped ins) (k : Nat) : Shaped (ins.take k) := by
  obtain ⟨ns, cs, rfl, nsm, short⟩ := sh
  rw [List.take_append]
  refine ⟨ns.take k, cs.take (k - ns.length), rfl, fun i mem => nsm i (List.mem_of_mem_take mem), ?_⟩
  rcases short with short | ⟨i, rfl⟩
  · exact .inl (by rw [List.length_take]; omega)
  · cases h : k - ns.length with
    | zero => exact .inl (by simp)
    | succ n =>
      cases n with
      | zero => exact .inl (by simp)
      | succ n => exact .inr ⟨i, by simp⟩

theorem keyAt_fold_nsm {s : Session} {sk} : ∀ {ns : List Input}, (∀ i ∈ ns, ∃ raw, i = Input.nsm raw) →
    KeyAt (ns.foldl step s) sk → KeyAt s sk := by
  intro ns
  induction ns generalizing s with
  | nil => intro _ h; exact h
  | cons i rest ih =>
    intro nsm h
    obtain ⟨raw, rfl⟩ := nsm _ List.mem_cons_self
    exact keyAt_step_nsm (ih (fun j mem => nsm j (List.mem_cons_of_mem _ mem)) h)

theorem ghost_fold_nsm {sk} : ∀ {ns : List Input} {g s}, (∀ i ∈ ns, ∃ raw, i = Input.nsm raw) →
    ghostAfter g s ns = some sk → g = some sk ∨ KeyAt s sk := by
  intro ns
  induction ns with
  | nil => intro g s _ h; exact .inl h
  | cons i rest ih =>
    intro g s nsm h
    obtain ⟨raw, rfl⟩ := nsm _ List.mem_cons_self
    rcases ih (fun j mem => nsm j (List.mem_cons_of_mem _ mem)) h with k | k
    · cases hk : keyOf s.phase with
      | none => simp [hk] at k; exact .inl k
      | some x => simp [hk] at k; subst k; exact .inr (.inl hk)
    · exact .inr (keyAt_step_nsm k)

theorem ghostAfter_append (g s xs ys) :
    ghostAfter g s (xs ++ ys) = ghostAfter (ghostAfter g s xs) (xs.foldl step s) ys := by
  induction xs generalizing g s with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem keyOf_step_fatal (s : Session) : keyOf (step s .fatal).phase = none := by
  rcases ProvableZdr.Gate.Contracts.Attempt.step_fatal_phase s with h | h | h <;> rw [h] <;> rfl

/-- The recorded key along a shaped list came from the start, or the start held it. -/
theorem ghost_shaped {ins g s sk} (sh : Shaped ins) (h : ghostAfter g s ins = some sk) :
    g = some sk ∨ KeyAt s sk := by
  obtain ⟨ns, cs, rfl, nsm, short⟩ := sh
  rw [ghostAfter_append] at h
  have back : ghostAfter g s ns = some sk ∨ KeyAt (ns.foldl step s) sk → g = some sk ∨ KeyAt s sk := by
    rintro (k | k)
    · exact ghost_fold_nsm nsm k
    · exact .inr (keyAt_fold_nsm nsm k)
  apply back
  generalize ghostAfter g s ns = g' at h ⊢
  generalize ns.foldl step s = s' at h ⊢
  rcases short with short | ⟨i, rfl⟩
  · match cs, short with
    | [], _ => exact .inl h
    | [i], _ =>
      simp only [ghostAfter] at h
      cases hk : keyOf s'.phase with
      | none => simp [hk] at h; exact .inl h
      | some x => simp [hk] at h; subst h; exact .inr (.inl hk)
  · simp only [ghostAfter, keyOf_step_fatal] at h
    change (keyOf s'.phase <|> g') = some sk at h
    cases hk : keyOf s'.phase with
    | none => simp [hk] at h; exact .inl h
    | some x => simp [hk] at h; subst h; exact .inr (.inl hk)

/-- A cut before which the session held `sk` as its LOAD key, or was in its NSM phase. -/
def Wit (h : List Edge) (sk : ByteArray) : Prop :=
  ∃ pre tail, h = pre ++ tail ∧ KeyAt (cutMon pre).session sk

theorem Wit.snoc {h sk} (w : Wit h sk) (e : Edge) : Wit (h ++ [e]) sk := by
  obtain ⟨pre, tail, rfl, k⟩ := w
  exact ⟨pre, tail ++ [e], by simp, k⟩

/-- Attempt `j` began at a serving stage over a prefix of the reads. -/
def AuthAt (h : List Edge) (j : Nat) : Prop :=
  ∃ g keys cs, (∀ X, ∃ R, records (readsOf installed h ++ X) = cs ++ R) ∧
    (∀ sk, g = some sk → Wit h sk) ∧ Stage g (.serving keys j) cs

theorem AuthAt.snoc {h j} (a : AuthAt h j) (e : Edge) : AuthAt (h ++ [e]) j := by
  obtain ⟨g, keys, cs, recs, wit, stage⟩ := a
  refine ⟨g, keys, cs, fun X => ?_, fun sk k => (wit sk k).snoc e, stage⟩
  rw [readsOf_snoc, ByteArray.append_assoc]
  exact recs _

def MonInv (h : List Edge) : Prop :=
  (∃ g, ParseInv (readsOf installed h) g (cutMon h).session ∧ ∀ sk, g = some sk → Wit h sk) ∧
    ∀ j, j < (cutMon h).attempts.size → AuthAt h j

theorem monAt_snoc (h : List Edge) (e : Edge) :
    (cutMon (h ++ [e])).session = (observe installed (cutMon h) e).session ∧
    (cutMon (h ++ [e])).attempts = (observe installed (cutMon h) e).attempts := by
  simp [cutMon, monitor, List.foldl_append]

theorem monInv_nil : MonInv [] :=
  ⟨⟨none, parseInv_init, fun _ k => by cases k⟩, fun j lt => by simp [cutMon, monitor] at lt⟩

theorem monInv_snoc {h : List Edge} (ih : MonInv h) (e : Edge) : MonInv (h ++ [e]) := by
  obtain ⟨⟨g, inv, wit⟩, auths⟩ := ih
  obtain ⟨sess, atts⟩ := monAt_snoc h e
  obtain ⟨ins, eqS, sh, wires, starts, -⟩ := observe_shape (cutMon h) e
  have reads : readsOf installed (h ++ [e]) = readsOf installed h ++ wiresOf ins := by
    rw [readsOf_snoc, wires]
  have witAt : ∀ g' k, ghostAfter g (cutMon h).session (ins.take k) = g' →
      ∀ sk, g' = some sk → Wit (h ++ [e]) sk := by
    intro g' k eq sk k'
    subst eq
    rcases ghost_shaped (sh.take k) k' with old | here
    · exact (wit sk old).snoc e
    · exact ⟨h, [e], rfl, here⟩
  refine ⟨⟨_, ?_, witAt _ ins.length (by rw [List.take_length])⟩, ?_⟩
  · rw [sess, eqS, reads]
    exact fold_inv inv ins
  · intro j lt
    rw [atts] at lt
    by_cases old : j < (cutMon h).attempts.size
    · exact (auths j old).snoc e
    · obtain ⟨k, keys, phase⟩ := starts j (Nat.le_of_not_lt old) lt
      have pre := fold_inv inv (ins.take k)
      rcases pre with done | ⟨cs, recs, stage⟩
      · rw [phase] at done; cases done
      · refine ⟨_, keys, cs, fun X => ⟨records (((ins.take k).foldl step (cutMon h).session).pending ++
          (wiresOf (ins.drop k) ++ X)), ?_⟩, witAt _ k rfl, ?_⟩
        · have split : readsOf installed (h ++ [e]) ++ X =
              (readsOf installed h ++ wiresOf (ins.take k)) ++ (wiresOf (ins.drop k) ++ X) := by
            rw [reads]
            conv => lhs; rw [← List.take_append_drop k ins]
            rw [wiresOf_append]
            simp [ByteArray.append_assoc]
          rw [split, recs]
        · rw [phase] at stage; exact stage

theorem monInv_all (h : List Edge) : MonInv h := by
  have rev : ∀ r : List Edge, MonInv r.reverse := by
    intro r
    induction r with
    | nil => exact monInv_nil
    | cons e r ih => rw [List.reverse_cons]; exact monInv_snoc ih e
  simpa using rev h.reverse

/-- The received LOAD key is the one the session held at a LOAD or NSM cut, and the first
NSM reply is a document (from `AttestedKey` and `NSMRequestsOk`). -/
def LoadKeyLink (tr : Trace) : Prop :=
  ∀ pre tail sk, tr.edges = pre ++ tail → KeyAt (cutMon pre).session sk →
    Spec.Gate.sk (received installed tr) = some sk ∧
      ∃ raw d, (received installed tr).nsm.head? = some raw ∧ document raw = some d

/-- Every attempt of the monitor has authenticated LOAD keys, weights with their exact
suffix, and a request path to its index. -/
theorem inputs_of_attempt {tr : Trace} {i : Nat} {q : Attempt}
    (idx : (monitor installed tr).attempts[i]? = some q) (link : LoadKeyLink tr) :
    ∃ kw keys rest weights reqs req, loadKeys (received installed tr) = some (kw, keys, rest) ∧
      weightsOf (received installed tr) = some (weights, reqs) ∧ RequestPath keys i 0 reqs req := by
  have lt : i < (cutMon tr.edges).attempts.size := by
    have := Array.getElem?_eq_some_iff.mp idx
    exact this.1
  obtain ⟨g, keys, cs, recs, wit, stage⟩ := (monInv_all tr.edges).2 i lt
  obtain ⟨R, frames⟩ := recs .empty
  rw [ByteArray.append_empty] at frames
  have key : ∀ sk, g = some sk → Spec.Gate.sk (received installed tr) = some sk := by
    intro sk k
    obtain ⟨pre, tail, split, at_⟩ := wit sk k
    exact (link pre tail sk split at_).1
  have doc : ∃ raw d, (received installed tr).nsm.head? = some raw ∧ document raw = some d := by
    cases hg : g with
    | none =>
      obtain ⟨kw, cs2, cs4, w, ⟨_, _, _, sk, ghost, _⟩, _⟩ := stage
      rw [hg] at ghost; cases ghost
    | some sk =>
      obtain ⟨pre, tail, split, at_⟩ := wit sk hg
      exact (link pre tail sk split at_).2
  obtain ⟨kw, rest, weights, reqs, req, l, w, p⟩ := inputs_of_serving stage frames key doc
  exact ⟨kw, keys, rest, weights, reqs, req, l, w, p⟩

end ProvableZdr.Gate.Contracts.Reply
