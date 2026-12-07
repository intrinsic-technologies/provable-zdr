import ProvableZdr.Gate.Proof.Sub.Port.AttestReturnValid
import ProvableZdr.Gate.Contracts.Reply.SessionEarly
import ProvableZdr.Gate.Contracts.Reply.Sub.Port.ObserveDraws
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor
import ProvableZdr.Gate.Contracts.Receive.AttestDrawAttempts

/-! # The monitor's draw phase follows the transcript's draws

Session-level facts for `attestValid`'s request alignment: in `.drawing` and
`.nsm`, the session reacts only to draws, NSM replies and the error inputs that
pause it. Wire bytes are only queued. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate


section EarlySession
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def step_eq_advance)
open ProvableZdr.Gate.Contracts.Reply (Early cls adv_drawing_cases adv_nsm_cases step_cases dispatch_cls)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- The attested early phases: drawing or NSM. -/
def EarlyAtt (p : Phase) : Prop := (∃ c k, p = .drawing c k) ∨ ∃ sk, p = .nsm sk

/-- The phase and the last action: what request alignment reads. -/
def Snap (s : Session) : Phase × Option Action := (s.phase, s.actions.back?)

theorem earlyAtt_early {p : Phase} (h : EarlyAtt p) : Early p := by
  rcases h with ⟨c, k, rfl⟩ | ⟨sk, rfl⟩ <;> exact .inr rfl

theorem adv_early_quiet {s : Session} (h : EarlyAtt s.phase) (i : Input) : Reading (Adv s i).phase = false := by
  rcases h with ⟨c, k, hp⟩ | ⟨sk, hp⟩
  · rcases adv_drawing_cases (input := i) hp with ⟨c', k', e⟩ | ⟨sk', e⟩ | e <;> rw [e] <;> rfl
  · rcases adv_nsm_cases (input := i) hp with e | e | ⟨raw, doc, _, _, e⟩ <;> rw [e] <;> rfl

theorem step_early_advance {s : Session} (h : EarlyAtt s.phase) (i : Input) : step s i = Adv s i :=
  step_eq_advance s i (adv_early_quiet h i)

theorem adv_early_other {s : Session} (h : EarlyAtt s.phase) {i : Input} (nd : ∀ b, i ≠ .draw b) :
    ((Adv s i).phase = s.phase ∧ (Adv s i).actions = s.actions) ∨ ¬ Early (Adv s i).phase := by
  rcases h with ⟨c, k, hp⟩ | ⟨sk, hp⟩
  all_goals
    rw [advance_def, hp]
    cases i
    all_goals first | exact (nd _ rfl).elim | skip
    all_goals simp only [pause_def, emit_def, sendFrame_def, hp]
    all_goals (repeat' split)
    all_goals (try (injections; subst_vars))
    all_goals simp_all [Early, cls]

theorem step_early_other {s : Session} (h : EarlyAtt s.phase) {i : Input} (nd : ∀ b, i ≠ .draw b) :
    ((step s i).phase = s.phase ∧ (step s i).actions = s.actions) ∨ ¬ Early (step s i).phase := by
  rw [step_early_advance h i]
  exact adv_early_other h nd

theorem step_draw_snap {s t : Session} (hs : EarlyAtt s.phase) (eq : Snap s = Snap t) (b : ByteArray) :
    Snap (step s (.draw b)) = Snap (step t (.draw b)) := by
  obtain ⟨hp, ha⟩ := Prod.mk.inj eq
  have ht : EarlyAtt t.phase := hp ▸ hs
  rw [step_early_advance hs, step_early_advance ht]
  rcases hs with ⟨c, k, h1⟩ | ⟨sk, h1⟩
  all_goals
    have h2 := hp.symm.trans h1
    rw [advance_def, advance_def, h1, h2]
    simp only [pause_def, emit_def, Snap]
    all_goals (repeat' split)
    all_goals simp_all

end EarlySession


section EdgeLevel
open ProvableZdr.Gate.Contracts.Reply (Early late_step observe_draw_shape Shaped DrawOK drawc)

theorem fold_late {s : Session} (h : ¬ Early s.phase) (ins : List Input) :
    ¬ Early (ins.foldl step s).phase := by
  induction ins generalizing s with
  | nil => exact h
  | cons i is ih => exact ih (late_step h)

/-- Draw-free inputs from an early state keep its snapshot or leave the early phases. -/
theorem fold_nodraw {s t : Session} (hs : EarlyAtt s.phase) (eq : Snap s = Snap t) (ins : List Input)
    (nd : ∀ i ∈ ins, ∀ b, i ≠ .draw b) :
    (EarlyAtt (ins.foldl step s).phase ∧ Snap (ins.foldl step s) = Snap t) ∨ ¬ Early (ins.foldl step s).phase := by
  induction ins generalizing s with
  | nil => exact .inl ⟨hs, eq⟩
  | cons i is ih =>
    simp only [List.foldl_cons]
    rcases step_early_other hs (nd i List.mem_cons_self) with ⟨p, a⟩ | late
    · have eq' : Snap (step s i) = Snap t := by
        unfold Snap at eq ⊢; rw [p, a]; exact eq
      exact ih (p ▸ hs) eq' (fun j m => nd j (List.mem_cons_of_mem _ m))
    · exact .inr (fold_late late is)

end EdgeLevel


/-! ## Draw fold tracking and transcript `sk` agreement -/

section DrawTracking
open ProvableZdr.Gate.Contracts.Reply (Early late_step observe_draw_shape Shaped DrawOK drawc
  acceptBytes_keep feed_eff)
open ProvableZdr.Gate.Contracts.Attempt (inv_forIn advance_def)

/-- One draw transition of the reference session. -/
abbrev drawStep (s : Session) (b : ByteArray) : Session := step s (.draw b)

/-- The transcript's draw filter (`received.draws` in `Spec/Gate/Trace.lean`). -/
def rxDraw (e : Edge) : Option ByteArray := do
  let c ← e.call
  guard (c.tid == pid1 && c.nr == 318)
  returnedBytes e c c.args.arg1

theorem rxAt_draws_eq (es : List Edge) : (rxAt installed es).draws = es.filterMap rxDraw := rfl

theorem drawc_some_iff {e : Edge} {b : ByteArray} :
    drawc e = some b ↔
      ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 318 ∧ c.result = some n ∧
        b = (returnedBytes e c c.args.arg1).getD .empty := by
  constructor
  · intro h
    unfold drawc at h
    cases hc : e.call with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      by_cases g : (c.tid == pid1 && c.nr == 318) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at g
        cases hr : c.result with
        | none => simp [g, guard, hr] at h
        | some n =>
          simp only [g, beq_self_eq_true, Bool.and_self, guard, ite_true, hr,
            Option.bind_some, Option.pure_def, Option.some.injEq] at h
          exact ⟨c, n, rfl, g.1, g.2, hr, h.symm⟩
      · simp [guard, g, failure, Alternative.failure] at h
  · rintro ⟨c, n, hc, ht, hn, hr, rfl⟩
    simp [drawc, hc, ht, hn, hr, guard]

theorem nsm_replies_nil_of_drawc {e : Edge} {b : ByteArray} (hd : drawc e = some b) :
    (installed.nsm.observe e).2 = [] := by
  obtain ⟨c, _, hc, _, hn, _, _⟩ := drawc_some_iff.mp hd
  unfold installed nsmAPI
  simp only [Option.get_some, guard, bind, Option.bind, pure, failure, Alternative.failure]
  split
  · rfl
  · cases hdec : e.decision <;> simp [hc, hn]

/-- Converse draw lemma: whenever `drawc e = some b`, `observe` feeds `.draw b`
with no NSM replies (`c.nr = 318 ≠ 16`), so the session advances by `step · (.draw b)`. -/
theorem observe_drawc_session (a : Monitor) {e : Edge} {b : ByteArray} (hd : drawc e = some b) :
    (observe installed a e).session = step a.session (.draw b) := by
  obtain ⟨c, n, hc, ht, hn, hr, rfl⟩ := drawc_some_iff.mp hd
  have hrep : (installed.nsm.observe e).2 = [] := nsm_replies_nil_of_drawc hd
  have hfor1 : ∀ (ops : List SocketOp) (m : Monitor),
      (Id.run do
        let mut x := m
        for op in ops do
          if let .stream id bs := op then
            if x.terminalKill || (e.call.bind (e.callFile ·)).bind installed.vsock.socketId != some id then
              x := {x with valid := false}
            else if (e.call.bind (e.callFile ·)).bind (installed.vsock.peer e.before) == some (3, 5000) then
              x := acceptBytes x bs
            else if (e.call.bind (e.callFile ·)).bind (installed.vsock.peer e.before) != some (3, 9000) then
              x := {x with valid := false}
        return x).session = m.session := by
    intro ops m
    exact inv_forIn (P := fun x => x.session = m.session) ops m _ rfl fun op x hx => by
      cases op with
      | stream id bs =>
        dsimp only
        repeat' split
        all_goals first | exact hx | exact (acceptBytes_keep x bs).1.trans hx
      | _ => exact hx
  unfold observe
  simp only [Id.run, bind, pure]
  have hloop1 := hfor1 (e.events.filterMap installed.vsock.output) a
  simp only [Id.run, bind, pure] at hloop1
  generalize h1 : (forIn (m := Id) (e.events.filterMap installed.vsock.output) a _) = a1 at hloop1 ⊢
  change _ = step a.session (.draw _)
  have hrep' : (installed.nsm.4 e).snd = [] := hrep
  simp only [hrep', forIn, List.forIn'_nil, hc, ht, hn, hr,
    show (318 == 57) = false from rfl, show (318 == 293) = false from rfl,
    show (318 == 61) = false from rfl, show (318 == 62) = false from rfl,
    show (318 == 1) = false from rfl, show (318 == 34) = false from rfl,
    show (318 == 2) = false from rfl, show (318 == 230) = false from rfl,
    show (318 == 0) = false from rfl, show (318 == 318) = true from rfl,
    bne_self_eq_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals
    simp only [(feed_eff _ _).1]
    exact congrArg (fun s => step s (.draw _)) hloop1

private theorem list_snoc_ind {α : Type _} {P : List α → Prop}
    (nil : P []) (snoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  have h : ∀ ys : List α, P ys.reverse := by
    intro ys
    induction ys with
    | nil => exact nil
    | cons y ys ih => simpa [List.reverse_cons] using snoc ys.reverse y ih
  simpa using h xs.reverse

theorem step_draw_earlyAtt_or_late {s : Session} (hs : EarlyAtt s.phase) (b : ByteArray) :
    EarlyAtt (step s (.draw b)).phase ∨ ¬ Early (step s (.draw b)).phase := by
  rcases hs with ⟨c, k, hp⟩ | ⟨sk, hp⟩
  · have hph := Receive.attest_draw_phase hp b
    rw [hph]
    split
    · split
      · exact .inl (.inr ⟨b, rfl⟩)
      · split
        · exact .inr (by simp [Early, Contracts.Reply.cls])
        · exact .inl (.inl ⟨c, k + 1, rfl⟩)
    · exact .inr (by simp [Early, Contracts.Reply.cls])
  · left; right
    refine ⟨sk, ?_⟩
    rw [step_early_advance (.inr ⟨sk, hp⟩), advance_def, hp]
    exact hp

/-- History-level simulation: starting from `.drawing nonce 0`, after any
arbitrary suffix `later`, either the monitor has left the early phases permanently or its
`(phase, actions.back?)` snapshot equals that of the pure draw fold over `later.filterMap drawc`. -/
theorem draw_fold_track {pre later : List Edge} {nonce : ByteArray}
    (start : (monAt installed pre).session.phase = .drawing nonce 0) :
    ¬ Early (monAt installed (pre ++ later)).session.phase ∨
      (EarlyAtt (monAt installed (pre ++ later)).session.phase ∧
        Snap (monAt installed (pre ++ later)).session =
          Snap ((later.filterMap drawc).foldl drawStep (monAt installed pre).session)) := by
  induction later using list_snoc_ind with
  | nil => exact .inr ⟨.inl ⟨nonce, 0, by simpa using start⟩, by simp⟩
  | snoc tail e ih =>
    have hcat : pre ++ (tail ++ [e]) = (pre ++ tail) ++ [e] := by simp
    rw [hcat]
    have hsnoc : (monAt installed ((pre ++ tail) ++ [e])).session =
        (observe installed (monAt installed (pre ++ tail)) e).session :=
      (Contracts.Reply.monAt_snoc (pre ++ tail) e).1
    rw [hsnoc]
    rcases ih with late | ⟨hEarly, hSnap⟩
    · left
      obtain ⟨ins, eqS, _, _⟩ := observe_draw_shape (monAt installed (pre ++ tail)) e
      rw [eqS]
      exact fold_late late ins
    · cases hd : drawc e with
      | none =>
        have hfm : (tail ++ [e]).filterMap drawc = tail.filterMap drawc := by
          simp [List.filterMap_append, hd]
        rw [hfm]
        obtain ⟨ins, eqS, _, dok⟩ := observe_draw_shape (monAt installed (pre ++ tail)) e
        rw [eqS]
        have noDraw : ∀ i ∈ ins, ∀ b, i ≠ .draw b := by
          intro i mem b eq
          subst eq
          have := dok b mem
          rw [hd] at this
          cases this
        rcases fold_nodraw hEarly hSnap ins noDraw with keep | late
        · exact .inr keep
        · exact .inl late
      | some b =>
        have hfm : (tail ++ [e]).filterMap drawc = tail.filterMap drawc ++ [b] := by
          simp [List.filterMap_append, hd]
        rw [hfm, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [observe_drawc_session (monAt installed (pre ++ tail)) hd]
        have hsnap' := step_draw_snap hEarly hSnap b
        rcases step_draw_earlyAtt_or_late hEarly b with hEarly' | late
        · exact .inr ⟨hEarly', hsnap'⟩
        · exact .inl late

private theorem drawStep_nsm_id {s : Session} {key : ByteArray}
    (hp : s.phase = .nsm key) (b : ByteArray) : drawStep s b = s := by
  cases s with
  | mk l ph p a => cases hp; rfl

private theorem drawStep_trunc_id {s : Session}
    (hp : s.phase = .truncating) (b : ByteArray) : drawStep s b = s := by
  cases s with
  | mk l ph p a => cases hp; rfl

private theorem drawStep_stopped_fold {s : Session} {key : ByteArray}
    (stopped : s.phase = .nsm key ∨ s.phase = .truncating) (ds : List ByteArray) :
    ds.foldl drawStep s = s := by
  induction ds with
  | nil => rfl
  | cons b bs ih =>
    have h1 : drawStep s b = s := by
      rcases stopped with h | h
      · exact drawStep_nsm_id h b
      · exact drawStep_trunc_id h b
    simp only [List.foldl_cons, h1, ih]

/-- Analogue of `Receive.attest_entropy_of_draws` when the draw fold is still in `.drawing`:
every draw fed so far was a 32-byte undecodable candidate. -/
theorem attest_drawing_of_draws {s : Session} {nonce attempt nonce' k} (draws : List ByteArray)
    (drawing : s.phase = .drawing nonce attempt) (room : attempt < 8)
    (still : (draws.foldl drawStep s).phase = .drawing nonce' k) :
    ∀ b ∈ draws, b.size = 32 ∧ Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b = none := by
  induction draws generalizing s attempt with
  | nil => intro b mem; cases mem
  | cons b bs ih =>
    simp only [List.foldl_cons] at still
    have trans := Receive.attest_draw_phase drawing b
    by_cases hsz : b.size = 32
    · simp only [hsz, ↓reduceIte] at trans
      cases hdec : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b with
      | some d =>
        rw [hdec] at trans
        rw [drawStep_stopped_fold (.inl trans) bs, trans] at still
        cases still
      | none =>
        rw [hdec] at trans
        by_cases hfull : attempt + 1 = 8
        · simp only [hfull, ↓reduceIte] at trans
          rw [drawStep_stopped_fold (key := b) (.inr trans) bs, trans] at still
          cases still
        · simp only [hfull, ↓reduceIte] at trans
          have hrest := ih trans (by omega) still
          intro x hx
          rcases List.mem_cons.mp hx with rfl | mem
          · exact ⟨hsz, hdec⟩
          · exact hrest x mem
    · simp only [hsz, ↓reduceIte] at trans
      rw [drawStep_stopped_fold (key := b) (.inr trans) bs, trans] at still
      cases still

theorem rxDraw_eq_drawc_of_size_pos {e : Edge} {b : ByteArray}
    (hd : drawc e = some b) (pos : 0 < b.size) : rxDraw e = some b := by
  obtain ⟨c, n, hc, ht, hn, hr, hb⟩ := drawc_some_iff.mp hd
  cases hret : returnedBytes e c c.args.arg1 with
  | none =>
    rw [hret] at hb
    simp [hb] at pos
  | some b' =>
    rw [hret] at hb
    simp only [Option.getD_some] at hb
    subst hb
    simp [rxDraw, hc, ht, hn, hret, guard]

theorem rxDraw_none_of_drawc_none {e : Edge} (hd : drawc e = none) : rxDraw e = none := by
  cases hrx : rxDraw e with
  | none => rfl
  | some b =>
    exfalso
    unfold rxDraw at hrx
    cases hc : e.call with
    | none => simp [hc] at hrx
    | some c =>
      rw [hc] at hrx
      simp only [Option.bind_eq_bind, Option.bind_some] at hrx
      by_cases g : (c.tid == pid1 && c.nr == 318) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at g
        simp only [g, beq_self_eq_true, Bool.and_self, guard, ite_true, Option.pure_def,
          Option.bind_some] at hrx
        cases hr : c.result with
        | none => simp [returnedBytes, hr] at hrx
        | some n =>
          have hsome := drawc_some_iff.mpr ⟨c, n, hc, g.1, g.2, hr, rfl⟩
          rw [hd] at hsome
          cases hsome
      · simp [g, guard, failure, Alternative.failure] at hrx

theorem filterMap_rxDraw_eq_drawc {es : List Edge}
    (pos : ∀ b ∈ es.filterMap drawc, 0 < b.size) :
    es.filterMap rxDraw = es.filterMap drawc := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases hd : drawc e with
    | none =>
      have hr := rxDraw_none_of_drawc_none hd
      simp only [List.filterMap_cons, hd, hr]
      exact ih (fun b mem => pos b (by simpa [hd] using mem))
    | some b =>
      have hb : 0 < b.size := pos b (by simp [hd])
      have hr := rxDraw_eq_drawc_of_size_pos hd hb
      simp only [List.filterMap_cons, hd, hr]
      exact congrArg (b :: ·) (ih (fun x mem => pos x (by simp [hd, mem])))

theorem filterMap_rxDraw_split {es : List Edge} {bad rest : List ByteArray} {key : ByteArray}
    (eq : es.filterMap drawc = bad ++ key :: rest)
    (hbad : ∀ b ∈ bad, 0 < b.size) (hkey : 0 < key.size) :
    ∃ rest', es.filterMap rxDraw = bad ++ key :: rest' := by
  obtain ⟨es1, es2, rfl, h1, h2⟩ := List.filterMap_eq_append_iff.mp eq
  obtain ⟨gap, eKey, tail, rfl, hgap, hhit, _⟩ := List.filterMap_eq_cons_iff.mp h2
  refine ⟨tail.filterMap rxDraw, ?_⟩
  have hprefix : (es1 ++ gap).filterMap drawc = bad := by
    rw [List.filterMap_append, h1, List.filterMap_eq_nil_iff.mpr hgap, List.append_nil]
  have hrx1 : (es1 ++ gap).filterMap rxDraw = bad := by
    rw [filterMap_rxDraw_eq_drawc (by rw [hprefix]; exact hbad), hprefix]
  have hrxKey : rxDraw eKey = some key := rxDraw_eq_drawc_of_size_pos hhit hkey
  rw [show es1 ++ (gap ++ eKey :: tail) = (es1 ++ gap) ++ eKey :: tail by simp]
  rw [List.filterMap_append, hrx1, List.filterMap_cons, hrxKey]

theorem sk_of_bad_key {rx : Received} {bad tail' : List ByteArray} {key : ByteArray} {d}
    (eq : rx.draws = bad ++ key :: tail') (bound : bad.length < 8)
    (hbad : ∀ b ∈ bad, b.size = 32 ∧ Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b = none)
    (hsz : key.size = 32) (hdec : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain key = some d) :
    sk rx = some key := by
  unfold sk
  rw [eq]
  have htake : (bad ++ key :: tail').take 8 = bad ++ key :: tail'.take (7 - bad.length) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    cases hrem : 8 - bad.length with
    | zero => omega
    | succ m =>
      have hm : m = 7 - bad.length := by omega
      subst hm
      rfl
  rw [htake]
  have hallBad : ∀ b ∈ bad, (b.size == 32) = true := fun b mem => beq_iff_eq.mpr (hbad b mem).1
  have htwAux : ∀ (xs : List ByteArray), (∀ b ∈ xs, (b.size == 32) = true) →
      (xs ++ key :: tail'.take (7 - bad.length)).takeWhile (fun b => b.size == 32) =
        xs ++ key :: (tail'.take (7 - bad.length)).takeWhile (fun b => b.size == 32) := by
    intro xs
    induction xs with
    | nil => intro _; simp [hsz]
    | cons x xs ih =>
      intro hx
      simp only [List.cons_append, List.takeWhile_cons, hx x List.mem_cons_self, ↓reduceIte]
      exact congrArg (x :: ·) (ih (fun b m => hx b (List.mem_cons_of_mem _ m)))
  have htw := htwAux bad hallBad
  rw [htw, List.findSome?_append]
  have hnoneBad : bad.findSome? (fun b => do
      let _ ← Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b
      return b) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro b mem
    simp [(hbad b mem).2]
  rw [hnoneBad, Option.none_or]
  simp [hdec]

theorem sk_none_of_all_bad {rx : Received}
    (hbad : ∀ b ∈ rx.draws, Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b = none) :
    sk rx = none := by
  unfold sk
  apply List.findSome?_eq_none_iff.mpr
  intro b mem
  have member := List.mem_of_mem_take ((List.takeWhile_sublist _).subset mem)
  simp [hbad b member]

theorem rxDraw_none_of_nr16 {e : Edge} {c : Call} (call : e.call = some c) (nr : c.nr = 16) :
    rxDraw e = none := by
  simp [rxDraw, call, nr, guard]

/-- Combine the draw fold tracking and the `sk` agreement: given a prefix `pre` at `.drawing nonce 0` with no prior draws,
any early-att state `h = pre ++ later` followed by a `c.nr = 16` edge with `sk rx = some key`
and `Hpke.publicKey key = some pk` must be in `.nsm key` with last action `.attest (attestation nonce pk)`. -/
theorem aligned_of_drawing_prefix {h pre later : List Edge} {e : Edge} {c : Call} {nonce key pk}
    (split : h = pre ++ later)
    (start : (monAt installed pre).session.phase = .drawing nonce 0)
    (noEarly : (rxAt installed pre).draws = [])
    (phase : EarlyAtt (monAt installed h).session.phase)
    (call : e.call = some c) (nr : c.nr = 16)
    (hsk : sk (rxAt installed (h ++ [e])) = some key)
    (hpk : Hpke.publicKey key = some pk) :
    (∃ k, (monAt installed h).session.phase = .nsm k) ∧
      (monAt installed h).session.actions.back? = some (.attest (attestation nonce pk)) := by
  subst split
  have htrack := draw_fold_track (later := later) start
  rcases htrack with late | ⟨_, hsnap⟩
  · exact (late (earlyAtt_early phase)).elim
  obtain ⟨hphEq, hactEq⟩ := Prod.mk.inj hsnap
  have hdrawsCat : (rxAt installed ((pre ++ later) ++ [e])).draws = later.filterMap rxDraw := by
    rw [rxAt_draws_eq, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, rxDraw_none_of_nr16 call nr]
    have hpre : pre.filterMap rxDraw = [] := noEarly
    simp [hpre]
  rcases phase with ⟨nonce', k, hdraw⟩ | ⟨key', hnsm⟩
  · exfalso
    have hfoldDraw : ((later.filterMap drawc).foldl drawStep (monAt installed pre).session).phase =
        .drawing nonce' k := hphEq.symm.trans hdraw
    have hallBad := attest_drawing_of_draws (later.filterMap drawc) start (by decide) hfoldDraw
    have hsame : later.filterMap rxDraw = later.filterMap drawc :=
      filterMap_rxDraw_eq_drawc (fun b mem => by have := (hallBad b mem).1; omega)
    have hnone : sk (rxAt installed ((pre ++ later) ++ [e])) = none := by
      apply sk_none_of_all_bad
      intro b mem
      rw [hdrawsCat, hsame] at mem
      exact (hallBad b mem).2
    rw [hnone] at hsk
    cases hsk
  · have hfoldNsm : ((later.filterMap drawc).foldl drawStep (monAt installed pre).session).phase =
        .nsm key' := hphEq.symm.trans hnsm
    obtain ⟨bad, rest, d, hsplit, hbound, hbad, hsz, hdec⟩ :=
      Receive.attest_entropy_of_draws (later.filterMap drawc) start (by decide) hfoldNsm
    obtain ⟨rest', hrxSplit⟩ :=
      filterMap_rxDraw_split hsplit (fun b mem => by have := (hbad b mem).1; omega) (by omega)
    have hsk' : sk (rxAt installed ((pre ++ later) ++ [e])) = some key' :=
      sk_of_bad_key (hdrawsCat.trans hrxSplit) (by simpa using hbound) hbad hsz hdec
    have hkeyEq : key' = key := Option.some.inj (hsk'.symm.trans hsk)
    subst hkeyEq
    obtain ⟨pk', hpk', hact'⟩ :=
      Receive.attest_action_of_draws (later.filterMap drawc) start (by decide) hfoldNsm
    have hpkEq : pk' = pk := Option.some.inj (hpk'.symm.trans hpk)
    subst hpkEq
    exact ⟨⟨key', hnsm⟩, hactEq.trans hact'⟩

end DrawTracking


/-! ## Sub-goal C: First `.attest → .attested` transition and `challenge rx = some nonce` -/

section ChallengeMatch
open ProvableZdr.Gate.Contracts.Reply (cls Early late_step early_step cutMon readsOf readsOf_snoc
  received_frames monInv_all observe_shape Shaped wiresOf wiresOf_append wiresOf_nsm
  drain_consumes Consumes.short dispatch_not_reading dispatch_attest reading_cls reading_early
  advance_cls attest_step_cls advance_ok session_done_step next_cons)
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def reading_def drain_def drain_quiet)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Pause" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause
local notation "Next" => privconst% ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame

/-- A session is drained when `drain` is a fixpoint for every fuel. -/
def Drained (s : Session) : Prop := ∀ fuel, Drain fuel s = s

theorem drained_init : Drained {} := by
  intro fuel
  cases fuel with
  | zero => rw [drain_def]
  | succ n => rw [drain_def]; rfl

theorem drained_of_not_reading {s : Session} (h : Reading s.phase = false) : Drained s :=
  fun fuel => drain_quiet fuel s h

theorem drained_drain_succ (n : Nat) (s : Session) : Drained (Drain (n + 1) s) := by
  rw [drain_def]
  simp only [Id.run, pure]
  split
  · rename_i h1
    intro fuel
    cases fuel with
    | zero => rw [drain_def]
    | succ f => rw [drain_def]; simp only [Id.run, pure, h1, ↓reduceIte]
  · rename_i h1
    split
    · exact drained_of_not_reading (by simp [pause_def, reading_def])
    · rename_i h2
      split
      · rename_i h3
        intro fuel
        cases fuel with
        | zero => rw [drain_def]
        | succ f => rw [drain_def]; simp only [Id.run, pure, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      · rename_i h3
        have hrd : Reading s.phase = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at h1
          cases hr : Reading s.phase with
          | true => rfl
          | false => exact (h1.1 hr).elim
        let rest := s.pending.extract (8 + Hpke.fromBE (s.pending.extract 4 8)) s.pending.size
        let fr : Frame := ⟨s.pending[3]!, s.pending.extract 8 (8 + Hpke.fromBE (s.pending.extract 4 8))⟩
        have hnotrd : Reading (Dispatch { s with pending := rest } fr).phase = false :=
          dispatch_not_reading (t := { s with pending := rest }) hrd fr
        change Drained (Drain n (Dispatch { s with pending := rest } fr))
        rw [drain_quiet n _ hnotrd]
        exact drained_of_not_reading hnotrd

theorem drained_step (s : Session) (i : Input) : Drained (step s i) :=
  drained_drain_succ ((Adv s i).pending.size / 8) (Adv s i)

theorem drained_foldl {s : Session} (hs : Drained s) (ins : List Input) :
    Drained (ins.foldl step s) := by
  induction ins generalizing s with
  | nil => exact hs
  | cons i is ih => exact ih (drained_step s i)

theorem drained_cutMon (h : List Edge) : Drained (cutMon h).session := by
  induction h using list_snoc_ind with
  | nil => exact drained_init
  | snoc p e ih =>
    rw [(Contracts.Reply.monAt_snoc p e).1]
    obtain ⟨ins, eqS, _, _, _, _⟩ := observe_shape (cutMon p) e
    rw [eqS]
    exact drained_foldl ih ins

theorem adv_attest_nsm {s : Session} (hatt : cls s.phase = .attest) (raw : ByteArray) :
    Adv s (.nsm raw) = s := by
  cases hp : s.phase with
  | attest => rw [advance_def, hp]
  | sending f next => rw [advance_def, hp]
  | _ => rw [hp] at hatt; cases hatt

theorem step_attest_nsm {s : Session} (hd : Drained s) (hatt : cls s.phase = .attest)
    (raw : ByteArray) : step s (.nsm raw) = s := by
  unfold step
  rw [adv_attest_nsm hatt raw]
  exact hd _

theorem fold_attest_nsm {s : Session} (hd : Drained s) (hatt : cls s.phase = .attest)
    {ns : List Input} (hns : ∀ i ∈ ns, ∃ raw, i = Input.nsm raw) :
    ns.foldl step s = s := by
  induction ns with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨raw, rfl⟩ := hns i List.mem_cons_self
    simp only [List.foldl_cons, step_attest_nsm hd hatt raw]
    exact ih (fun j m => hns j (List.mem_cons_of_mem _ m))

theorem readsOf_append_eq (prior suffix : List Edge) :
    readsOf installed (prior ++ suffix) = readsOf installed prior ++ readsOf installed suffix := by
  unfold readsOf
  rw [List.filterMap_append, List.foldl_append, Contracts.Reply.foldl_append_from]

theorem late_cutMon_append {pre tail : List Edge} (late : ¬ Early (cutMon pre).session.phase) :
    ¬ Early (cutMon (pre ++ tail)).session.phase := by
  induction tail using list_snoc_ind with
  | nil => simpa using late
  | snoc xs e ih =>
    rw [show pre ++ (xs ++ [e]) = (pre ++ xs) ++ [e] by simp, (Contracts.Reply.monAt_snoc (pre ++ xs) e).1]
    obtain ⟨ins, eqS, _, _, _, _⟩ := observe_shape (cutMon (pre ++ xs)) e
    rw [eqS]
    exact fold_late ih ins

/-- On the edge where the session transitions from `cls = .attest` to `cls = .attested`,
it dispatches one tag-1 frame `f`, enters `.drawing f.body 0`, and `Next .attest 1` on any
extension of the wire reads returns `some (f, _)`. -/
theorem attest_leave_edge {p : List Edge} {e : Edge}
    (hp : cls (cutMon p).session.phase = .attest)
    (he : cls (cutMon (p ++ [e])).session.phase = .attested) :
    ∃ f : Frame, f.kind = 1 ∧ (cutMon (p ++ [e])).session.phase = .drawing f.body 0 ∧
      ∀ more : ByteArray, ∃ rest,
        Next .attest 1 (records (readsOf installed (p ++ [e]) ++ more)) = some (f, rest) := by
  have hsnoc := (Contracts.Reply.monAt_snoc p e).1
  obtain ⟨ins, eqS, ⟨ns, cs, rfl, hns, hshort⟩, hwires, _, _⟩ := observe_shape (cutMon p) e
  have hfoldNsm := fold_attest_nsm (drained_cutMon p) hp hns
  have hsess : (cutMon (p ++ [e])).session = cs.foldl step (cutMon p).session := by
    rw [hsnoc, eqS, List.foldl_append, hfoldNsm]
  have hwcs : wiresOf cs = (Contracts.Reply.rxc installed e).getD .empty := by
    rw [wiresOf_append, wiresOf_nsm hns, ByteArray.empty_append] at hwires
    exact hwires
  rcases hshort with hlen | ⟨i, rfl⟩
  · match cs, hlen with
    | [], _ =>
      rw [hsess] at he
      simp [hp] at he
    | [i], _ =>
      simp only [List.foldl_cons, List.foldl_nil] at hsess
      have hwire : Contracts.Reply.wireOf i = (Contracts.Reply.rxc installed e).getD .empty := by
        simpa [wiresOf] using hwcs
      let s0 := (cutMon p).session
      let a := Adv s0 i
      have hclsA : cls a.phase = .attest ∨ cls a.phase = .done := by
        have st := advance_cls s0 i
        rw [hp] at st
        exact attest_step_cls st
      obtain ⟨fs, t, cons, res⟩ := drain_consumes (a.pending.size / 8 + 1) a
      have hstep : (cutMon (p ++ [e])).session = Drain (a.pending.size / 8 + 1) a := hsess
      rcases res with res | res
      · rw [res] at hstep
        rcases cons.short with ⟨_, rfl⟩ | ⟨f, rest, head, _, rfl⟩
        · rw [hstep] at he
          rcases hclsA with h | h <;> rw [h] at he <;> cases he
        · have haAtt : a.phase = .attest := by
            rcases hclsA with ha | hd
            · exact reading_early head.reading (.inl ha)
            · exact (reading_cls head.reading hd).elim
          have hdisp := dispatch_attest (t := {a with pending := rest}) haAtt f
          rw [hstep] at he ⊢
          by_cases hk : f.kind = 1
          · simp only [hk, ↓reduceIte] at hdisp
            refine ⟨f, hk, hdisp, fun more => ?_⟩
            obtain ⟨g, parseInv, _⟩ := (monInv_all p).1
            rcases parseInv with hdone | ⟨cs0, recs0, stage0⟩
            · rw [hp] at hdone; cases hdone
            rw [hp] at stage0
            change ∀ R, Next .attest 1 (cs0 ++ R) = Next .attest 1 R at stage0
            have hpend : a.pending = s0.pending ++ Contracts.Reply.wireOf i := by
              rcases (advance_ok s0 i).1 with h | h
              · exact h
              · rw [haAtt] at h; cases h
            refine ⟨records (rest ++ more), ?_⟩
            rw [readsOf_snoc, ← hwire, ByteArray.append_assoc, recs0, ← ByteArray.append_assoc,
              ← hpend, head.records more, stage0]
            have hok : lengthOk .attest f.kind f.body.size = true := haAtt ▸ head.lengthOk
            rw [next_cons hok]
            simp only [hk, ↓reduceIte]
          · simp only [hk, ↓reduceIte] at hdisp
            rw [hdisp] at he
            cases he
      · rw [res, pause_def] at hstep
        rw [hstep] at he
        cases he
  · -- cs = [.fatal, i]: after `.fatal`, cls = .done and stays .done
    simp only [List.foldl_cons, List.foldl_nil] at hsess
    have hfat : cls (step (cutMon p).session .fatal).phase = .done := by
      rcases Contracts.Attempt.step_fatal_phase (cutMon p).session with h | h | h <;> rw [h] <;> rfl
    have hdone := session_done_step (input := i) hfat
    rw [hsess] at he
    rw [hdone] at he
    cases he

/-- Find the shortest prefix where the session leaves `cls = .attest`. -/
private theorem first_leave_attest {h : List Edge}
    (left : cls (cutMon h).session.phase ≠ .attest) :
    ∃ k, 0 < k ∧ k ≤ h.length ∧
      cls (cutMon (h.take k)).session.phase ≠ .attest ∧
      ∀ j, j < k → cls (cutMon (h.take j)).session.phase = .attest := by
  have go : ∀ n,
      (∀ j, j ≤ n → cls (cutMon (h.take j)).session.phase = .attest) ∨
      (∃ k, 0 < k ∧ k ≤ n ∧
        cls (cutMon (h.take k)).session.phase ≠ .attest ∧
        ∀ j, j < k → cls (cutMon (h.take j)).session.phase = .attest) := by
    intro n
    induction n with
    | zero =>
      left
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rfl
    | succ m ih =>
      rcases ih with hall | ⟨k, hpos, hle, hne, hmin⟩
      · by_cases hm : cls (cutMon (h.take (m + 1))).session.phase = .attest
        · left
          intro j hj
          by_cases hjm : j = m + 1
          · subst hjm; exact hm
          · exact hall j (by omega)
        · right
          exact ⟨m + 1, Nat.succ_pos m, Nat.le_refl _, hm, fun j hj => hall j (by omega)⟩
      · right
        exact ⟨k, hpos, by omega, hne, hmin⟩
  rcases go h.length with hall | hex
  · exact (left (by simpa using hall h.length (Nat.le_refl _))).elim
  · exact hex

/-- Sub-goal C: any history `h` whose monitor is in `EarlyAtt` splits as `h = pre ++ later`
where `pre` enters `.drawing nonce 0`, every proper prefix of `pre` is in `cls = .attest`,
and any extension of `h` with `challenge rx = some c'` has `c' = nonce`. -/
theorem attest_drawing_prefix {h : List Edge} (early : EarlyAtt (monAt installed h).session.phase) :
    ∃ pre later nonce, h = pre ++ later ∧
      (monAt installed pre).session.phase = .drawing nonce 0 ∧
      (∀ j, j < pre.length → cls (monAt installed (pre.take j)).session.phase = .attest) ∧
      (∀ extra : List Edge, ∀ c', challenge (rxAt installed (h ++ extra)) = some c' → c' = nonce) := by
  have hnotAtt : cls (cutMon h).session.phase ≠ .attest := by
    rcases early with ⟨c, k, hp⟩ | ⟨sk, hp⟩ <;> simp [hp, cls]
  obtain ⟨k, hpos, hle, hne, hmin⟩ := first_leave_attest hnotAtt
  let pre := h.take k
  let later := h.drop k
  have hsplit : h = pre ++ later := (List.take_append_drop k h).symm
  have hpreEarly : Early (cutMon pre).session.phase := by
    apply Classical.byContradiction
    intro hlate
    exact late_cutMon_append (tail := later) hlate (hsplit ▸ earlyAtt_early early)
  have hpreAttested : cls (cutMon pre).session.phase = .attested := by
    rcases hpreEarly with ha | ha
    · exact (hne ha).elim
    · exact ha
  let p := h.take (k - 1)
  have hlt : k - 1 < h.length := by omega
  let e := h[k - 1]'hlt
  have hpreEq : pre = p ++ [e] := by
    show h.take k = h.take (k - 1) ++ [h[k - 1]'hlt]
    have hk : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]
    rfl
  have hpAtt : cls (cutMon p).session.phase = .attest := hmin (k - 1) (by omega)
  obtain ⟨f, _, hdraw, hnext⟩ := attest_leave_edge hpAtt (hpreEq ▸ hpreAttested)
  refine ⟨pre, later, f.body, hsplit, hpreEq.symm ▸ hdraw, ?_, ?_⟩
  · intro j hj
    have hjle : j < k := by
      have hlen : pre.length = k := List.length_take_of_le hle
      omega
    have htake : pre.take j = h.take j := by
      simp [pre, List.take_take, Nat.min_eq_left (Nat.le_of_lt hjle)]
    rw [htake]
    exact hmin j hjle
  · intro extra c' hch
    have hframes : (rxAt installed (h ++ extra)).frames =
        records (readsOf installed (p ++ [e]) ++ readsOf installed (later ++ extra)) := by
      rw [received_frames]
      change records (readsOf installed (h ++ extra)) = _
      rw [hsplit, hpreEq, List.append_assoc, readsOf_append_eq]
    obtain ⟨rest, hnf⟩ := hnext (readsOf installed (later ++ extra))
    unfold challenge at hch
    rw [hframes, hnf] at hch
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hch
    by_cases hsz : (f.body.size == 32) = true
    · simp only [hsz, guard, ite_true, Option.pure_def, Option.bind_some, Option.some.injEq] at hch
      exact hch.symm
    · simp [hsz, guard, failure, Alternative.failure] at hch

end ChallengeMatch

end ProvableZdr.Gate.Proof
