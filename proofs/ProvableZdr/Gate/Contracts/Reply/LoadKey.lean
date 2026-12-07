import ProvableZdr.Gate.Contracts.Reply.SessionMonitor
import ProvableZdr.Gate.Contracts.Reply.NsmEdge
import ProvableZdr.Gate.Contracts.Reply.SessionEarly
import ProvableZdr.Gate.Contracts.Reply.EdgeCut
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix

/-! The received LOAD key and NSM document are the session's. A trace with an
attempt leaves the early phases on exactly one NSM-reply edge, into sending the
document before LOAD; the cut after it is at the ATTEST site, where the machine
invariant attests the key. Every cut that holds a LOAD key holds that one. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- Named premise (`nsm_reply_enter_none`): PID 1 is not at a site
marker right after the edge carrying an NSM reply. -/
def NsmReplySite : Prop := ∀ {h w} {e : Edge}, Invariant installed h e.before w →
  Engine.step P e.before e.decision = .next e.after e.events →
  (installed.nsm.observe e).2 ≠ [] → enterSite e.after = none

/-- From the site cases (`GatePost`): an edge carrying an NSM reply starts at the ATTEST site. -/
def AttestRequestSite : Prop := ∀ {h w} {e : Edge}, Invariant installed h e.before w →
  Engine.step P e.before e.decision = .next e.after e.events →
  (installed.nsm.observe e).2 ≠ [] → siteAt h e.before = .attest

/-! ### Folding session steps -/

theorem fold_late {s : Session} : ∀ ins : List Input, ¬ Early s.phase → ¬ Early (ins.foldl step s).phase := by
  intro ins; induction ins generalizing s with
  | nil => intro h; exact h
  | cons i rest ih => intro h; exact ih (late_step h)

theorem fold_done {s : Session} : ∀ ins : List Input, cls s.phase = .done → cls (ins.foldl step s).phase = .done := by
  intro ins; induction ins generalizing s with
  | nil => intro h; exact h
  | cons i rest ih => intro h; exact ih (session_done_step h)

theorem fold_early_back {s : Session} (ins : List Input) (h : Early (ins.foldl step s).phase) : Early s.phase :=
  Classical.byContradiction fun n => fold_late ins n h

theorem fold_nsm {sk} : ∀ (ins : List Input) (s : Session), base s.phase = .nsm sk →
    Early (ins.foldl step s).phase → base (ins.foldl step s).phase = .nsm sk := by
  intro ins; induction ins with
  | nil => intro s h _; exact h
  | cons i rest ih =>
    intro s h e
    exact ih (step s i) (nsm_step h (fold_early_back rest e)) e

theorem fold_key_back {sk} : ∀ (ins : List Input) (s : Session), ¬ Early s.phase →
    keyOf (ins.foldl step s).phase = some sk → keyOf s.phase = some sk := by
  intro ins; induction ins with
  | nil => intro s _ h; exact h
  | cons i rest ih =>
    intro s n h
    rcases key_step (ih (step s i) (late_step n) h) with k | b
    · exact k
    · exact absurd (.inr (cls_of_base_nsm b)) n

/-- Without NSM inputs an early session stays early or ends. -/
theorem fold_no_nsm {s : Session} : ∀ ins : List Input, (∀ raw, Input.nsm raw ∉ ins) → Early s.phase →
    Early (ins.foldl step s).phase ∨ cls (ins.foldl step s).phase = .done := by
  intro ins; induction ins generalizing s with
  | nil => intro _ h; exact .inl h
  | cons i rest ih =>
    intro no h
    have rest' : ∀ raw, Input.nsm raw ∉ rest := fun raw m => no raw (List.mem_cons_of_mem _ m)
    rcases early_step (input := i) h with e | d | ⟨_, raw, _, _, hi, _⟩
    · exact ih rest' e
    · exact .inr (fold_done rest d)
    · exact absurd (hi ▸ List.mem_cons_self) (no raw)

theorem not_starting {p : Phase} (h : Early p ∨ cls p = .done) : ∀ k i, p ≠ .starting k i := by
  intro k i e; subst e; rcases h with (x | x) | x <;> cases x

/-! ### Monitor cuts -/

theorem cut_late {h : List Edge} {e : Edge} (n : ¬ Early (cutMon h).session.phase) :
    ¬ Early (cutMon (h ++ [e])).session.phase := by
  obtain ⟨ins, eqS, -⟩ := observe_shape (cutMon h) e
  rw [(monAt_snoc h e).1, eqS]
  exact fold_late ins n

theorem cuts_late {h : List Edge} : ∀ tail : List Edge, ¬ Early (cutMon h).session.phase →
    ¬ Early (cutMon (h ++ tail)).session.phase := by
  intro tail; induction tail generalizing h with
  | nil => intro n; simpa using n
  | cons x t ih => intro n; simpa using ih (h := h ++ [x]) (cut_late n)

theorem early_before {pre : List Edge} (tail : List Edge) (h : Early (cutMon (pre ++ tail)).session.phase) :
    Early (cutMon pre).session.phase :=
  Classical.byContradiction fun n => cuts_late tail n h

theorem cuts_nsm {sk} {h : List Edge} : ∀ tail : List Edge, base (cutMon h).session.phase = .nsm sk →
    Early (cutMon (h ++ tail)).session.phase → base (cutMon (h ++ tail)).session.phase = .nsm sk := by
  intro tail; induction tail generalizing h with
  | nil => intro b _; simpa using b
  | cons x t ih =>
    intro b e
    have e' : Early (cutMon ((h ++ [x]) ++ t)).session.phase := by simpa using e
    have one : base (cutMon (h ++ [x])).session.phase = .nsm sk := by
      obtain ⟨ins, eqS, -⟩ := observe_shape (cutMon h) x
      have early1 := early_before t e'
      rw [(monAt_snoc h x).1, eqS] at early1 ⊢
      exact fold_nsm ins _ b early1
    simpa using ih one e'

theorem cuts_key_back {sk} {h : List Edge} : ∀ tail : List Edge, ¬ Early (cutMon h).session.phase →
    keyOf (cutMon (h ++ tail)).session.phase = some sk → keyOf (cutMon h).session.phase = some sk := by
  intro tail; induction tail generalizing h with
  | nil => intro _ k; simpa using k
  | cons x t ih =>
    intro n k
    have k' := ih (h := h ++ [x]) (cut_late n) (by simpa using k)
    obtain ⟨ins, eqS, -⟩ := observe_shape (cutMon h) x
    rw [(monAt_snoc h x).1, eqS] at k'
    exact fold_key_back ins _ n k'

/-- The edge on which the session leaves the early phases, on an NSM document reply. -/
def Leaves (H : List Edge) : Prop :=
  ∃ pre e post sk raw doc, H = pre ++ e :: post ∧ (installed.nsm.observe e).2 = [raw] ∧
    document raw = some doc ∧ (cutMon pre).session.phase = .nsm sk ∧
    (cutMon (pre ++ [e])).session.phase = .sending ⟨0x81, doc⟩ (.load sk)

def LeaveInv (h : List Edge) : Prop :=
  (Early (cutMon h).session.phase ∧ (cutMon h).attempts.size = 0) ∨
  (cls (cutMon h).session.phase = .done ∧ (cutMon h).attempts.size = 0) ∨ Leaves h

theorem pushed_none {a : Monitor} {s : Session} {x : Monitor} (p : Pushed a s x) (no : ∀ k i, s.phase ≠ .starting k i) :
    x.attempts.size = a.attempts.size := by
  rcases p with same | ⟨_, keys, ph⟩
  · exact same
  · exact absurd ph (no _ _)

theorem leaveInv_snoc {h : List Edge} (old : LeaveInv h) (e : Edge) : LeaveInv (h ++ [e]) := by
  obtain ⟨sess, atts⟩ := monAt_snoc h e
  rcases old with ⟨early, zero⟩ | ⟨done, zero⟩ | ⟨pre, e0, post, sk, raw, doc, split, rest⟩
  · by_cases hr : (installed.nsm.observe e).2 = []
    · obtain ⟨ins, eqS, -, -, starts, from_⟩ := observe_shape (cutMon h) e
      have no : ∀ raw, Input.nsm raw ∉ ins := fun raw m => by simpa [hr] using from_ raw m
      have noTake : ∀ k raw, Input.nsm raw ∉ ins.take k := fun k raw m => no raw (List.mem_of_mem_take m)
      have size : (cutMon (h ++ [e])).attempts.size = 0 := by
        rw [atts]
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨k, keys, ph⟩ := starts 0 (by omega) (by omega)
        exact not_starting (fold_no_nsm (ins.take k) (noTake k) early) _ _ ph
      rcases fold_no_nsm ins no early with e' | d
      · exact .inl ⟨by rw [sess, eqS]; exact e', size⟩
      · exact .inr (.inl ⟨by rw [sess, eqS]; exact d, size⟩)
    · obtain ⟨raw, one, hs, hp⟩ := observe_nsm_edge (cutMon h) e hr
      rcases early_step (input := .nsm raw) early with e' | d | ⟨sk, raw', doc, hph, hi, hd, hstep⟩
      · exact .inl ⟨by rw [sess, hs]; exact e', by rw [atts, pushed_none hp (not_starting (.inl e')), zero]⟩
      · exact .inr (.inl ⟨by rw [sess, hs]; exact d, by rw [atts, pushed_none hp (not_starting (.inr d)), zero]⟩)
      · cases hi
        exact .inr (.inr ⟨h, e, [], sk, raw, doc, rfl, one, hd, hph, by rw [sess, hs, hstep]⟩)
  · obtain ⟨ins, eqS, -, -, starts, -⟩ := observe_shape (cutMon h) e
    have size : (cutMon (h ++ [e])).attempts.size = 0 := by
      rw [atts]
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨k, keys, ph⟩ := starts 0 (by omega) (by omega)
      exact not_starting (.inr (fold_done (ins.take k) done)) _ _ ph
    exact .inr (.inl ⟨by rw [sess, eqS]; exact fold_done ins done, size⟩)
  · exact .inr (.inr ⟨pre, e0, post ++ [e], sk, raw, doc, by simp [split], rest⟩)

theorem leaveInv_all (h : List Edge) : LeaveInv h := by
  have rev : ∀ r : List Edge, LeaveInv r.reverse := by
    intro r
    induction r with
    | nil => exact .inl ⟨.inl rfl, rfl⟩
    | cons e r ih => rw [List.reverse_cons]; exact leaveInv_snoc ih e
  simpa using rev h.reverse

/-! ### The received NSM document -/

theorem length_le_flatMap {α β : Type} (f : α → List β) {L : List α} {x : α} (m : x ∈ L) :
    (f x).length ≤ (L.flatMap f).length := by
  induction L with
  | nil => cases m
  | cons y L ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih m; omega

theorem nsm_replies_single {H pre post : List Edge} {e : Edge} {raw : ByteArray} (split : H = pre ++ e :: post)
    (one : (installed.nsm.observe e).2 = [raw])
    (ok : NSMRequestsOk installed (history H) (rxAt installed H)) :
    (rxAt installed H).nsm = [raw] := by
  obtain ⟨_, _, reqs, _⟩ := nsm_reply_facts (e := e) (by rw [one]; simp)
  have total : (nsmRequests installed (history H)).length ≤ 1 := by
    rcases ok with z | ⟨_, _, _, _, _, _, single⟩
    · rw [z]; simp
    · rw [single]; simp
  have quiet : ∀ e' ∈ pre ++ post, (installed.nsm.observe e').2 = [] := by
    intro e' mem
    cases hq : (installed.nsm.observe e').2 with
    | nil => rfl
    | cons y ys =>
    exfalso
    have ne : (installed.nsm.observe e').2 ≠ [] := by rw [hq]; simp
    obtain ⟨_, _, reqs', _⟩ := nsm_reply_facts ne
    have : (installed.nsm.observe e).1.length + (installed.nsm.observe e').1.length ≤
        (nsmRequests installed (history H)).length := by
      unfold nsmRequests history
      simp only [split, List.flatMap_append, List.flatMap_cons, List.length_append]
      rcases List.mem_append.mp mem with m | m
      · have := length_le_flatMap (fun e => (installed.nsm.observe e).1) m
        omega
      · have := length_le_flatMap (fun e => (installed.nsm.observe e).1) m
        omega
    have a : 0 < (installed.nsm.observe e).1.length := by
      cases hl : (installed.nsm.observe e).1 with
      | nil => exact absurd hl reqs
      | cons _ _ => simp
    have b : 0 < (installed.nsm.observe e').1.length := by
      cases hl : (installed.nsm.observe e').1 with
      | nil => exact absurd hl reqs'
      | cons _ _ => simp
    omega
  change H.flatMap (fun e => (installed.nsm.observe e).2) = [raw]
  rw [split, List.flatMap_append, List.flatMap_cons, one]
  rw [List.flatMap_eq_nil_iff.mpr (fun e' m => quiet e' (List.mem_append_left _ m)),
    List.flatMap_eq_nil_iff.mpr (fun e' m => quiet e' (List.mem_append_right _ m))]
  rfl

/-! ### The link -/

theorem received_eq (tr : Trace) : received installed tr = rxAt installed tr.edges := by
  cases tr; rfl

theorem monitor_eq (tr : Trace) : monitor installed tr = cutMon tr.edges := by
  cases tr; rfl

/-- With an attempt, the received LOAD key and the first NSM reply are the session's. -/
theorem load_key_link_of (site : NsmReplySite) (attest : AttestRequestSite) {tr : Trace} {last w}
    (inv : Invariant installed tr.edges last w) {i : Nat} {q : Attempt}
    (idx : (monitor installed tr).attempts[i]? = some q) : LoadKeyLink tr := by
  have pos : 0 < (cutMon tr.edges).attempts.size := by
    rw [← monitor_eq]; have := (Array.getElem?_eq_some_iff.mp idx).1; omega
  obtain ⟨pre, e, post, sk, raw, doc, split, one, hdoc, before, after⟩ : Leaves tr.edges := by
    rcases leaveInv_all tr.edges with ⟨_, z⟩ | ⟨_, z⟩ | l
    · omega
    · omega
    · exact l
  have hr : (installed.nsm.observe e).2 ≠ [] := by rw [one]; simp
  -- The invariant and the engine step at the reply edge.
  have reach : Reached installed (pre ++ e :: post) last := split ▸ inv.reached
  have stepE := (CallSetup.last_segment reach).1
  obtain ⟨v, invPre⟩ : ∃ v, Invariant installed pre e.before v := by
    obtain ⟨v, src⟩ := inv.prefix pre.length e (by simp [split])
    exact ⟨v, by simpa [split] using src⟩
  obtain ⟨v', invAfter⟩ := after_edge inv split
  have siteAfter : siteAt (pre ++ [e]) e.after = .attest := by
    have none := site invPre stepE hr
    have before := attest invPre stepE hr
    simp only [siteAt, none, Option.getD_none, List.foldl_append, List.foldl_cons, List.foldl_nil] at before ⊢
    exact before
  have key := (invAfter.endpoint.refined.wire (by simp)).attested sk (by rw [siteAfter]; simp)
    (.inr ⟨_, after⟩)
  have skRx : Spec.Gate.sk (received installed tr) = some sk := by
    rw [received_eq, split]
    obtain ⟨_, draws, _⟩ := received_prefix installed (pre ++ [e]) post
    exact sk_extends (by simpa using draws) key.derived
  have docRx : ∃ raw d, (received installed tr).nsm.head? = some raw ∧ document raw = some d := by
    refine ⟨raw, doc, ?_, hdoc⟩
    rw [received_eq, nsm_replies_single split one inv.endpoint.nsm]
    rfl
  intro pre' tail sk' split' held
  refine ⟨?_, docRx⟩
  rw [skRx]
  congr 1
  have earlyPre : Early (cutMon pre).session.phase := by rw [before]; exact .inr rfl
  have lateAfter : ¬ Early (cutMon (pre ++ [e])).session.phase := by
    rw [after]; simp [Early, cls]
  rw [split] at split'
  rcases List.append_eq_append_iff.mp split'.symm with ⟨a', hpre, _⟩ | ⟨c', hpre', hc⟩
  · -- An early cut: its key is the NSM key, kept until the reply edge.
    subst hpre
    have early' := early_before a' earlyPre
    have b : base (cutMon pre').session.phase = .nsm sk' := by
      rcases held with k | b
      · rw [early_keyOf early'] at k; cases k
      · exact b
    have := cuts_nsm a' b earlyPre
    rw [before] at this
    cases this; rfl
  · cases c' with
    | nil =>
      simp at hpre'; subst hpre'
      have b : base (cutMon pre').session.phase = .nsm sk' := by
        rcases held with k | b
        · rw [early_keyOf earlyPre] at k; cases k
        · exact b
      rw [before] at b; cases b; rfl
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨hx, _⟩ := hc
      subst hx
      have hp : pre' = (pre ++ [e]) ++ c'' := by simp [hpre']
      subst hp
      have late := cuts_late c'' lateAfter
      have k : keyOf (cutMon ((pre ++ [e]) ++ c'')).session.phase = some sk' := by
        rcases held with k | b
        · exact k
        · exact absurd (.inr (cls_of_base_nsm b)) late
      have := cuts_key_back c'' lateAfter k
      rw [after] at this
      simp [keyOf] at this
      exact this

end ProvableZdr.Gate.Contracts.Reply
