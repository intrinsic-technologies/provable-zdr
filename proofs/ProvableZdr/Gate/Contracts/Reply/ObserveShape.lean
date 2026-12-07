import ProvableZdr.Gate.Contracts.Reply.SessionStep
import ProvableZdr.Gate.Contracts.Attempt.Observe
import ProvableZdr.Gate.Contracts.Attempt.History
import ProvableZdr.Gate.Proof.BootModel

/-! The session's inputs on one monitor edge: NSM replies first, then at
most one input from the call (two when the truncation follows a FATAL).
The wire bytes fed are exactly the edge's contribution to the received
reads, and a new attempt begins at a STARTING phase reached on the way. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Proof (installed)

/-- The edge's contribution to the received session reads (as in `received`). -/
def rxc (m : Model) (e : Edge) : Option ByteArray := do
  let c ← e.call
  guard (c.tid == pid1 && c.nr == 0)
  let f ← e.callFile c
  guard (m.vsock.peer e.before f == some (3,5000))
  returnedBytes e c c.args.arg2

/-- The wire bytes in a list of inputs. -/
def wiresOf : List Input → ByteArray
  | [] => .empty
  | i :: rest => wireOf i ++ wiresOf rest

theorem wiresOf_append (xs ys : List Input) : wiresOf (xs ++ ys) = wiresOf xs ++ wiresOf ys := by
  induction xs with
  | nil => simp [wiresOf]
  | cons x xs ih => simp [wiresOf, ih, ByteArray.append_assoc]

/-- NSM inputs first, then at most one call input, or FATAL and one more. -/
def Shaped (ins : List Input) : Prop :=
  ∃ ns cs, ins = ns ++ cs ∧ (∀ i ∈ ns, ∃ raw, i = Input.nsm raw) ∧ (cs.length ≤ 1 ∨ ∃ i, cs = [.fatal, i])

section Effects
open ProvableZdr.Gate.Contracts.Attempt (feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_session)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

theorem modifyAttempt_size (a : Monitor) (f : Attempt → Attempt) :
    (ModifyAttempt a f).attempts.size = a.attempts.size := by
  rw [modifyAttempt_def]; split <;> simp

/-- A new attempt only at a STARTING phase, at index `attempts.size`. -/
def Pushed (b : Monitor) (s : Session) (x : Monitor) : Prop :=
  x.attempts.size = b.attempts.size ∨
    (x.attempts.size = b.attempts.size + 1 ∧ ∃ keys, s.phase = .starting keys b.attempts.size)

theorem feed_eff (b : Monitor) (input : Input) :
    (Feed b input).session = step b.session input ∧ Pushed b (step b.session input) (Feed b input) := by
  rw [feed_def]
  dsimp only [Id.run]
  repeat' split
  all_goals simp_all [Pushed, modifyAttempt_size, modifyAttempt_session, pure]

/-- At most one non-wire session input, and the pushes it allows. -/
def Eff1 (b x : Monitor) : Prop :=
  (x.session = b.session ∧ x.attempts.size = b.attempts.size) ∨
    ∃ input, wireOf input = .empty ∧ (∀ raw, input ≠ .nsm raw) ∧ x.session = step b.session input ∧
      Pushed b (step b.session input) x

theorem feed_eff1 {b b' : Monitor} (s : b'.session = b.session) (z : b'.attempts.size = b.attempts.size)
    (input : Input) (w : wireOf input = .empty) (n : ∀ raw, input ≠ .nsm raw) : Eff1 b (Feed b' input) := by
  obtain ⟨hs, hp⟩ := feed_eff b' input
  rw [s] at hs hp
  refine .inr ⟨input, w, n, hs, ?_⟩
  unfold Pushed at *
  rw [z] at hp
  exact hp

macro "eff1_leaf" : tactic => `(tactic| first
  | exact .inl ⟨rfl, rfl⟩
  | exact .inl ⟨modifyAttempt_session _ _, modifyAttempt_size _ _⟩
  | (apply feed_eff1 <;> (first | rfl | exact modifyAttempt_session _ _ | exact modifyAttempt_size _ _ | (simp [modifyAttempt_session, modifyAttempt_size]; done) | (intro _ h; cases h))))

theorem requestStep_eff (b : Monitor) (q : Attempt) (e : Edge) (c : Call) (n : Int) :
    Eff1 b (RequestStep b q e c n) := by
  rw [requestStep_def]
  -- `generalize` alone is beta-reduced out of the proof term. Under `id`, `rd` stays a local in
  -- every cast `split` makes, so no kernel check unfolds `requestDeadlines` (whose
  -- `* 1000000` over an open lifetime costs one Nat step per unit in nanoda).
  generalize requestDeadlines = rd
  revert rd
  refine id fun rd => ?_
  dsimp only [Id.run]
  repeat' split
  all_goals eff1_leaf

theorem fileStep_eff (b : Monitor) (e : Edge) (c : Call) (n : Int) : Eff1 b (FileStep b e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals eff1_leaf

end Effects

section Main
open ProvableZdr.Gate.Contracts.Attempt (inv_forIn modifyAttempt_session)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-- Each new attempt began at a STARTING phase reached along a prefix of the inputs. -/
def AttOK (a : Monitor) (ins : List Input) (x : Monitor) : Prop :=
  ∀ j, a.attempts.size ≤ j → j < x.attempts.size →
    ∃ k, k ≤ ins.length ∧ ∃ keys, ((ins.take k).foldl step a.session).phase = .starting keys j

/-- NSM inputs, each a reply observed on this edge. -/
def NsmFrom (e : Edge) (ins : List Input) : Prop :=
  ∀ raw, Input.nsm raw ∈ ins → raw ∈ (installed.nsm.observe e).2

/-- Before the call is examined: only NSM inputs, each from this edge's replies. -/
def PreCall (a : Monitor) (e : Edge) (b : Monitor) : Prop :=
  ∃ ns, (∀ i ∈ ns, ∃ raw, i = Input.nsm raw) ∧ NsmFrom e ns ∧ b.session = ns.foldl step a.session ∧ AttOK a ns b

/-- The edge's full effect. -/
def Done (a : Monitor) (e : Edge) (x : Monitor) : Prop :=
  ∃ ins, x.session = ins.foldl step a.session ∧ Shaped ins ∧
    wiresOf ins = (rxc installed e).getD .empty ∧ AttOK a ins x ∧ NsmFrom e ins

theorem AttOK.same {a ins b x} (h : AttOK a ins b) (z : x.attempts.size = b.attempts.size) : AttOK a ins x :=
  fun j lo hi => h j lo (z ▸ hi)

theorem AttOK.snoc {a ins b x i} (h : AttOK a ins b) (s : b.session = ins.foldl step a.session)
    (p : Pushed b (step b.session i) x) : AttOK a (ins ++ [i]) x := by
  intro j lo hi
  by_cases old : j < b.attempts.size
  · obtain ⟨k, le, keys, ph⟩ := h j lo old
    exact ⟨k, by simp; omega, keys, by rw [List.take_append_of_le_length le]; exact ph⟩
  · rcases p with same | ⟨grow, keys, ph⟩
    · omega
    · have : j = b.attempts.size := by omega
      subst this
      refine ⟨ins.length + 1, by simp, keys, ?_⟩
      rw [List.take_of_length_le (by simp), List.foldl_append, ← s]
      exact ph

theorem PreCall.keep {a e b x} (hb : PreCall a e b) (s : x.session = b.session)
    (z : x.attempts.size = b.attempts.size) : PreCall a e x := by
  obtain ⟨ns, nsm, from_, sess, att⟩ := hb
  exact ⟨ns, nsm, from_, s.trans sess, att.same z⟩

theorem NsmFrom.snoc {e ins i} (h : NsmFrom e ins) (n : ∀ raw, i = Input.nsm raw → raw ∈ (installed.nsm.observe e).2) :
    NsmFrom e (ins ++ [i]) := by
  intro raw mem
  rcases List.mem_append.mp mem with m | m
  · exact h raw m
  · exact n raw (List.mem_singleton.mp m).symm

theorem PreCall.nsm {a e b} (hb : PreCall a e b) (raw : ByteArray) (mem : raw ∈ (installed.nsm.observe e).2) :
    PreCall a e (Feed b (.nsm raw)) := by
  obtain ⟨ns, nsm, from_, sess, att⟩ := hb
  obtain ⟨fs, fp⟩ := feed_eff b (.nsm raw)
  refine ⟨ns ++ [.nsm raw], ?_, from_.snoc (fun r h => by cases h; exact mem), ?_, att.snoc sess fp⟩
  · intro i m
    rcases List.mem_append.mp m with m | m
    · exact nsm i m
    · exact ⟨raw, List.mem_singleton.mp m⟩
  · rw [fs, List.foldl_append, ← sess]; rfl

theorem acceptBytes_keep (b : Monitor) (bs : ByteArray) :
    (acceptBytes b bs).session = b.session ∧ (acceptBytes b bs).attempts.size = b.attempts.size := by
  unfold acceptBytes
  dsimp only [Id.run]
  repeat' split
  all_goals simp [modifyAttempt_session, modifyAttempt_size, pure]

theorem wiresOf_nsm : ∀ {ns : List Input}, (∀ i ∈ ns, ∃ raw, i = Input.nsm raw) → wiresOf ns = .empty
  | [], _ => rfl
  | i :: rest, h => by
    obtain ⟨raw, rfl⟩ := h i List.mem_cons_self
    simp [wiresOf, wireOf, wiresOf_nsm (fun j m => h j (List.mem_cons_of_mem _ m))]

theorem done_of_eff1 {a e b x} (hb : PreCall a e b) (eff : Eff1 b x)
    (w : (rxc installed e).getD .empty = .empty) : Done a e x := by
  obtain ⟨ns, nsm, from_, sess, att⟩ := hb
  rcases eff with ⟨s, z⟩ | ⟨i, wi, ni, s, p⟩
  · exact ⟨ns, s.trans sess, ⟨ns, [], by simp, nsm, .inl (by simp)⟩, by rw [w, wiresOf_nsm nsm], att.same z, from_⟩
  · refine ⟨ns ++ [i], by rw [s, sess, List.foldl_append]; rfl, ⟨ns, [i], rfl, nsm, .inl (by simp)⟩, ?_,
      att.snoc sess (sess ▸ p), from_.snoc (fun r h => (ni r h).elim)⟩
    rw [w, wiresOf_append, wiresOf_nsm nsm]
    simp [wiresOf, wi]

theorem done_wire {a e b b' bs} (hb : PreCall a e b) (s : b'.session = b.session)
    (z : b'.attempts.size = b.attempts.size) (hr : rxc installed e = some bs) : Done a e (Feed b' (.wire bs)) := by
  obtain ⟨ns, nsm, from_, sess, att⟩ := hb
  obtain ⟨fs, fp⟩ := feed_eff b' (.wire bs)
  refine ⟨ns ++ [.wire bs], by rw [fs, s, sess, List.foldl_append]; rfl, ⟨ns, [.wire bs], rfl, nsm, .inl (by simp)⟩,
    ?_, (att.same z).snoc (s.trans sess) fp, from_.snoc (fun r h => by cases h)⟩
  rw [hr, wiresOf_append, wiresOf_nsm nsm]; simp [wiresOf, wireOf]

theorem done_fatal {a e b y next i} (hb : PreCall a e b) (hy : y.session = step b.session .fatal)
    (py : Pushed b (step b.session .fatal) y) (s : next.session = y.session)
    (z : next.attempts.size = y.attempts.size) (wi : wireOf i = .empty) (ni : ∀ raw, i ≠ .nsm raw)
    (w : (rxc installed e).getD .empty = .empty) : Done a e (Feed next i) := by
  obtain ⟨ns, nsm, from_, sess, att⟩ := hb
  obtain ⟨fs, fp⟩ := feed_eff next i
  have sess1 : y.session = (ns ++ [Input.fatal]).foldl step a.session := by
    rw [hy, List.foldl_append, ← sess]; rfl
  have att2 := ((att.snoc sess py).same z).snoc (s.trans sess1) fp
  have list : ns ++ [Input.fatal, i] = (ns ++ [Input.fatal]) ++ [i] := by simp
  have from2 := (from_.snoc (i := Input.fatal) (fun r h => by cases h)).snoc (i := i) (fun r h => (ni r h).elim)
  refine ⟨ns ++ [Input.fatal, i], ?_, ⟨ns, [Input.fatal, i], rfl, nsm, .inr ⟨i, rfl⟩⟩, ?_, list ▸ att2, list ▸ from2⟩
  · rw [fs, s, sess1, list]; simp [List.foldl_append]
  · rw [w, list, wiresOf_append, wiresOf_append, wiresOf_nsm nsm]
    simp [wiresOf, wi, show wireOf Input.fatal = .empty from rfl]

theorem rxc_some {m : Model} {e : Edge} {bs} (h : rxc m e = some bs) :
    ∃ c f, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ e.callFile c = some f ∧
      m.vsock.peer e.before f = some (3,5000) ∧ returnedBytes e c c.args.arg2 = some bs := by
  unfold rxc at h
  cases hc : e.call with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    by_cases g : (c.tid == pid1 && c.nr == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at g
      cases hf : e.callFile c with
      | none => simp [g, guard, hf] at h
      | some f =>
        by_cases p : m.vsock.peer e.before f = some (3,5000)
        · simp [g, guard, hf, p] at h
          exact ⟨c, f, rfl, g.1, g.2, hf, p, h⟩
        · simp [g, guard, hf, p, failure, Alternative.failure] at h
    · simp [guard, g, failure, Alternative.failure] at h

theorem rxc_empty_of {e : Edge}
    (h : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 0 → ∀ f, e.callFile c = some f →
      installed.vsock.peer e.before f = some (3,5000) → ∀ bs, returnedBytes e c c.args.arg2 = some bs → bs.size = 0) :
    (rxc installed e).getD .empty = .empty := by
  cases hr : rxc installed e with
  | none => rfl
  | some bs =>
    obtain ⟨c, f, hc, ht, hn, hf, hp, hb⟩ := rxc_some hr
    have zero := h c hc ht hn f hf hp bs hb
    obtain ⟨data⟩ := bs
    have : data = #[] := Array.eq_empty_of_size_eq_zero zero
    subst this
    rfl

theorem rxc_of_obs {e : Edge} {c : Call} {bs : ByteArray} (hc : e.call = some c)
    (ht : ¬(c.tid != pid1) = true) (hn : (c.nr == 0) = true)
    (hp : ((e.call.bind fun x => e.callFile x).bind (installed.vsock.peer e.before) == some (3,5000)) = true)
    (hr : returnedBytes e c c.args.arg2 = some bs) : rxc installed e = some bs := by
  rw [hc] at hp
  simp only [Option.bind_some, beq_iff_eq] at hp
  cases hf : e.callFile c with
  | none => rw [hf] at hp; cases hp
  | some f =>
    rw [hf, Option.bind_some] at hp
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at ht
    simp only [beq_iff_eq] at hn
    unfold rxc
    simp only [hc, Option.bind_eq_bind, Option.bind_some, ht, hn, beq_self_eq_true, Bool.and_self, guard,
      ite_true, hf, hp, hr]
    rfl

theorem gen_have_jp0 {P : Monitor → Prop} (C : Prop) {v : PUnit → Id Monitor}
    {body : (PUnit → Id Monitor) → Id Monitor}
    (hv : ∀ r, C → P (v r)) (hb : ∀ J : PUnit → Id Monitor, (∀ r, C → P (J r)) → P (body J)) :
    P (have J := v; body J) := hb v hv

open Lean Meta Elab Tactic in
/-- On `P (have J := v; body J)` with a join point taking no monitor: when `body` tests the
session peer (port 5000), every call of `J` happens off the positive session-read path, so
`J` may assume condition `c`; otherwise it assumes `True`. -/
elab "gen_jp0_step " c:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "gen_jp0_step: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "gen_jp0_step: not a have"
  let vty ← whnfR (← inferType v)
  match vty with
  | .forallE _ _ (.forallE _ _ _ _) _ => throwError "gen_jp0_step: a monitor join point"
  | .forallE _ _ _ _ => pure ()
  | _ => throwError "gen_jp0_step: not a join point"
  let peerTest := (← instantiateMVars body).find? (fun x => x == .lit (.natVal 5000)) |>.isSome
  let cond ← if peerTest then Term.elabTerm c (some (.sort .zero)) else pure (mkConst ``True)
  let e ← mkAppOptM ``gen_have_jp0 #[some pred, some cond, some v, some body]
  replaceMainGoal (← g.apply e)

theorem gen_bind_forIn {Q P : Monitor → Prop} {α : Type} (L : List α) (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor) (h0 : Q init)
    (hb : ∀ x b, Q b → Q (ForInStep.value (body x b))) (hk : ∀ b, Q b → P (k b)) :
    P (bind (forIn L init body) k) :=
  hk _ (inv_forIn L init body h0 hb)

theorem gen_bind_forIn_mem {Q P : Monitor → Prop} {α : Type} (L : List α) (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor) (h0 : Q init)
    (hb : ∀ x ∈ L, ∀ b, Q b → Q (ForInStep.value (body x b))) (hk : ∀ b, Q b → P (k b)) :
    P (bind (forIn L init body) k) := by
  apply hk
  induction L generalizing init with
  | nil => rw [List.forIn_nil]; exact h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hx := hb x List.mem_cons_self init h0
    revert hx
    generalize body x init = r
    intro hx
    cases r with
    | done b => exact hx
    | yield b => exact ih b hx (fun y m => hb y (List.mem_cons_of_mem _ m))

theorem gen_have_jp1 {P Pin : Monitor → Prop} {v : PUnit → Monitor → Id Monitor}
    {body : (PUnit → Monitor → Id Monitor) → Id Monitor}
    (hv : ∀ r b, Pin b → P (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, Pin b → P (J r b)) → P (body J)) :
    P (have J := v; body J) := hb v hv

open Lean Meta Elab Tactic in
/-- On `P (have J := v; body J)` with a monitor-taking join point, prove it with input predicate `Pin`. -/
elab "gen_jp_step " pin:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "gen_jp_step: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "gen_jp_step: not a have"
  let vty ← whnfR (← inferType v)
  match vty with
  | .forallE _ _ (.forallE _ _ _ _) _ => pure ()
  | _ => throwError "gen_jp_step: not a monitor join point"
  let pinE ← Term.elabTerm pin none
  let e ← mkAppOptM ``gen_have_jp1 #[some pred, some pinE, some v, some body]
  replaceMainGoal (← g.apply e)

macro "rxc_tac" : tactic => `(tactic| first | assumption | (
  apply rxc_empty_of
  intro c hc ht hn f hf hp bs hbs
  have rc := ProvableZdr.Gate.Contracts.Attempt.returned_count hbs
  simp_all <;> omega))

theorem observe_shape (a : Monitor) (e : Edge) :
    ∃ ins, (observe installed a e).session = ins.foldl step a.session ∧ Shaped ins ∧
      wiresOf ins = (rxc installed e).getD .empty ∧
      (∀ j, a.attempts.size ≤ j → j < (observe installed a e).attempts.size →
        ∃ k keys, ((ins.take k).foldl step a.session).phase = .starting keys j) ∧
      ∀ raw, Input.nsm raw ∈ ins → raw ∈ (installed.nsm.observe e).2 := by
  suffices fin : Done a e (observe installed a e) by
    obtain ⟨ins, s, sh, w, att, from_⟩ := fin
    exact ⟨ins, s, sh, w, fun j lo hi => let ⟨k, _, keys, p⟩ := att j lo hi; ⟨k, keys, p⟩, from_⟩
  have pre0 : PreCall a e a := ⟨[], by simp, (fun _ m => nomatch m), rfl, (fun j lo hi => absurd hi (by omega))⟩
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := PreCall a e) _ _ _ _ pre0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.keep rfl rfl
      | exact hb.keep (acceptBytes_keep b _).1 (acceptBytes_keep b _).2
  · intro b hb
    inv_have_step
    split
    gen_jp_step (PreCall a e)
    · intro r b hb
      refine gen_bind_forIn_mem (Q := PreCall a e) _ _ _ _ hb ?_ ?_
      · intro raw mem b' hb'
        exact hb'.nsm raw (by rw [‹installed.nsm.observe e = _›]; exact mem)
      · intro b hb
        repeat' (first
          | gen_jp_step (PreCall a e)
          | gen_jp0_step ((rxc installed e).getD .empty = .empty)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (apply done_of_eff1
             case hb => assumption
             case eff => eff1_leaf
             case w => rxc_tac)
          | (apply done_of_eff1
             case hb => assumption
             case eff => exact requestStep_eff _ _ _ _ _
             case w => rxc_tac)
          | (apply done_of_eff1
             case hb => assumption
             case eff => exact fileStep_eff _ _ _ _
             case w => rxc_tac)
          | (apply done_fatal
             case hb => assumption
             case hy => exact (feed_eff _ _).1
             case py => exact (feed_eff _ _).2
             case s => rfl
             case z => rfl
             case wi => rfl
             case ni => (intro _ h; cases h)
             case w => rxc_tac)
          | (apply done_wire
             case hb => assumption
             case s => rfl
             case z => rfl
             case hr => (apply rxc_of_obs <;> assumption))
          | exact (‹∀ r : PUnit, True → Done a e _› _ trivial)
          | (refine (‹∀ r : PUnit, (rxc installed e).getD .empty = .empty → Done a e _› _ ?_); rxc_tac)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.keep rfl rfl)
      · exact hJ _ _ hb

end Main

end ProvableZdr.Gate.Contracts.Reply
