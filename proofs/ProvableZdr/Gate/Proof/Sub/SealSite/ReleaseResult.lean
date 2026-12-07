import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleasePhase
import ProvableZdr.Gate.Contracts.Reply.ReleaseTime

/-! The release sleep's zero result (piece 4 (b)).

Monitor level. While the session waits to reply, a completed PID-1 `clock_nanosleep` with result
zero moves a still-valid monitor to the reply frame's `.sending` phase
(`observe_release_zero`): the monitor checks the requested time against the reply deadline of the
active attempt, which is the deadline the waiting phase carries (`DlOk`), so the wake is not early. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def drain_def feed_def modifyAttempt_def requestStep_def
  fileStep_def reading_def modifyAttempt_active modifyAttempt_session inv_forIn inv_ite inv_pure inv_have
  inv_have_jp0 inv_have_jp1)
open ProvableZdr.Gate.Contracts.Reply (wake_phase)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- The phase after the reply wake. -/
abbrev wakeNext (k : Keys) (i : Nat) : Phase := if i+1 == 2^64 then .paused else .ready k (i+1)

/-- A valid monitor is sending frame `f`, then moves to `nx`. -/
structure SendsIf (f : Frame) (nx : Phase) (b : Monitor) : Prop where
  intro ::
  out : b.valid = true → b.session.phase = .sending f nx

/-- The session is `S`, and the deadline fold holds. -/
structure SesDl (S : Session) (b : Monitor) : Prop where
  ses : b.session = S
  ok : DlOk b

theorem SendsIf.inval {f nx} (b : Monitor) : SendsIf f nx {b with valid := false} :=
  ⟨fun v => Bool.noConfusion v⟩

theorem feed_valid {a : Monitor} {input : Input} (v : (Feed a input).valid = true) : a.valid = true := by
  revert v
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals (intro v; simp only [pure] at v; first
    | exact v
    | exact Bool.noConfusion v
    | simpa only [act_modify_valid] using v)

theorem waiting_nsm {S : Session} {k i r f} (ph : S.phase = .waitingToReply k i r f) (raw : ByteArray) :
    step S (.nsm raw) = S := by
  obtain ⟨life, p, bytes, acts⟩ := S
  cases ph
  unfold step
  rw [advance_def]
  simp only []
  rw [drain_def]
  simp only [reading_def, Bool.not_false, Bool.true_or, ↓reduceIte, pure, Id.run]

theorem fileStep_waiting {b : Monitor} {k i r f} (ph : b.session.phase = .waitingToReply k i r f)
    (e : Edge) (c : Call) (n : Int) : FileStep b e c n = b := by
  rw [fileStep_def]
  simp only [Id.run]
  split <;> first | rfl | simp_all

theorem SesDl.inval {S : Session} {b : Monitor} (h : SesDl S b) : SesDl S {b with valid := false} :=
  ⟨h.ses, h.ok.congr rfl rfl rfl (fun v => Bool.noConfusion v)⟩

theorem SesDl.acceptBytes {S : Session} {b : Monitor} (h : SesDl S b) (bs : ByteArray) :
    SesDl S (acceptBytes b bs) :=
  ⟨(acceptBytes_session _ _).trans h.ses, h.ok.acceptBytes _⟩

theorem SesDl.nsm {S : Session} {b : Monitor} {k i r f} (h : SesDl S b) (ph : S.phase = .waitingToReply k i r f)
    (raw : ByteArray) : SesDl S (Feed b (.nsm raw)) := by
  refine ⟨?_, feed_dlOk h.ok (fun t0 hin => by rcases hin with hin | hin <;> cases hin)⟩
  rw [feed_session, h.ses, waiting_nsm ph]

section
attribute [local irreducible] requestDeadlines timespec

/-- The good branch of the release completion: the requested time is the reply deadline. -/
theorem release_good {b : Monitor} {S : Session} {q : Attempt} {j t killAt replyAt : Nat} {w0 : Nat}
    {k i r f} {G : Attempt → Attempt}
    (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f)
    (act : b.active = some j) (found : b.attempts[j]? = some q)
    (ht : q.t = some t) {rd : Nat → Nat → Option (Nat × Nat)} (hrd : requestDeadlines = rd)
    (hd : rd t b.session.lifetimeMs = some (killAt, replyAt))
    (hwhen : ¬(w0 != replyAt) = true) :
    SendsIf f (wakeNext k i) (Feed (ModifyAttempt b G) (.wake w0)) := by
  refine ⟨fun v => ?_⟩
  have bv : b.valid = true := by
    have := feed_valid v; rwa [act_modify_valid] at this
  subst hrd
  have dl := hb.ok.dl bv j q act found
  rw [hb.ses] at dl hd
  unfold DlS at dl
  rw [ph] at dl
  obtain ⟨t0, ka, ht0, hd0⟩ := dl
  rw [ht] at ht0
  cases ht0
  rw [hd] at hd0
  cases hd0
  have we : w0 = replyAt := by simpa using hwhen
  subst we
  rw [feed_session, modifyAttempt_session, hb.ses, wake_phase ph]
  simp [wakeNext]

/-- With no active attempt, a valid waiting monitor is impossible. -/
theorem release_noActive {b : Monitor} {S : Session} {k i r f} {e : Edge} {c : Call} {n : Int} {nx}
    (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f) (hn : ∀ j, b.active = some j → False) :
    SendsIf f nx (FileStep b e c n) := by
  refine ⟨fun v => ?_⟩
  have pb : b.session.phase = .waitingToReply k i r f := by rw [hb.ses]; exact ph
  rw [fileStep_waiting pb] at v
  have := hb.ok.act.active v (by rw [pb]; trivial)
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp this
  exact (hn j hj).elim

theorem release_noAttempt {b : Monitor} {S : Session} {k i r f} {e : Edge} {c : Call} {n : Int} {nx} {j}
    (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f) (hj : b.active = some j)
    (hq : ∀ q, b.attempts[j]? = some q → False) :
    SendsIf f nx (FileStep b e c n) := by
  refine ⟨fun _ => ?_⟩
  have lt := hb.ok.act.bound j hj
  exact (hq _ (Array.getElem?_eq_getElem lt)).elim

theorem release_phase_ne {b : Monitor} {S : Session} {k i r f} {p : Phase}
    (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f) (h : b.session.phase = p) :
    p = .waitingToReply k i r f := by
  rw [← h, hb.ses, ph]

set_option maxHeartbeats 4000000 in
/-- The request step of a zero-result release sleep. -/
theorem requestStep_release {b : Monitor} {S : Session} {q : Attempt} {e : Edge} {c : Call} {k i r f} {j}
    (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f)
    (act : b.active = some j) (found : b.attempts[j]? = some q) (nr : c.nr = 230) :
    SendsIf f (wakeNext k i) (RequestStep b q e c 0) := by
  rw [requestStep_def]
  generalize hrd : requestDeadlines = rd
  rw [nr]
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact SendsIf.inval _
    | exact absurd ‹(230 : Nat) = _› (by decide)
    | exact (‹(230 : Nat) = 230 → False› rfl).elim
    | exact absurd ‹((0 : Int) == -4) = true› (by decide)
    | exact absurd ‹((0 : Int) != 0) = true› (by decide)
    | exact absurd (release_phase_ne hb ph ‹_›) (fun h => Phase.noConfusion h)
    | skip
  all_goals exact release_good hb ph act found (by assumption) hrd (by assumption) (by assumption)

end

/-- A loop keeps `P`, and the rest of the block maps `P` to `Q`. -/
theorem bind_forIn2 {P Q : Monitor → Prop} {α : Type} (L : List α) (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor) (h0 : P init)
    (hb : ∀ x b, P b → P (ForInStep.value (body x b))) (hk : ∀ b, P b → Q (k b)) :
    Q (bind (forIn L init body) k) :=
  hk _ (inv_forIn L init body h0 hb)

/-- A `do` join point taking the monitor, which maps `P` to `Q`. -/
theorem have_jp1_2 {P Q : Monitor → Prop} {v : PUnit → Monitor → Id Monitor}
    {body : (PUnit → Monitor → Id Monitor) → Id Monitor}
    (hv : ∀ r b, P b → Q (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, P b → Q (J r b)) → Q (body J)) :
    Q (have J := v; body J) := hb v hv

open Lean Meta Elab Tactic in
/-- On a goal `Q (have J := v; body J)` with a join point `J` taking the monitor, apply
`have_jp1_2` with the given input predicate `P`. -/
elab "inv_jp2 " p:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "inv_jp2: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "inv_jp2: not a have"
  let ty ← mkArrow (mkConst ``ProvableZdr.Spec.Gate.Monitor) (mkSort levelZero)
  let P ← Tactic.elabTerm p (some ty)
  let e ← mkAppOptM ``have_jp1_2 #[some P, some pred, some v, some body]
  replaceMainGoal (← g.apply e)

open Lean Meta Elab Tactic in
/-- On a goal `P (have J := v; body J)` whose join point `v` is small, substitute it, so that each
use keeps the facts of its branch. -/
elab "inv_have_small" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "inv_have_small: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "inv_have_small: not a have"
  let vty ← whnfR (← inferType v)
  unless vty.isForall do throwError "inv_have_small: not a join point"
  unless v.approxDepth.toNat ≤ 12 do throwError "inv_have_small: big join point"
  let e ← mkAppOptM ``inv_have #[some pred, none, some v, some body]
  replaceMainGoal (← g.apply e)

theorem call_res_none' {c : Call} {n : Int} (res : c.result = some n) (h : ∀ k, c.result = some k → False) :
    False := h _ res

theorem requestStep_release' {b : Monitor} {S : Session} {q : Attempt} {e : Edge} {c : Call} {k i r f} {j}
    {n : Int} (hb : SesDl S b) (ph : S.phase = .waitingToReply k i r f)
    (act : b.active = some j) (found : b.attempts[j]? = some q) (nr : c.nr = 230)
    (hn : c.result = some n) (res : c.result = some 0) :
    SendsIf f (wakeNext k i) (RequestStep b q e c n) := by
  obtain rfl : n = 0 := Option.some.inj (hn.symm.trans res)
  exact requestStep_release hb ph act found nr

theorem call_tid_ne {c : Call} (tid : c.tid = pid1) (h : (c.tid != pid1) = true) : False := by
  simp [tid] at h

theorem call_nr_ne {c : Call} {m : Nat} (nr : c.nr = 230) (hm : m ≠ 230) (h : (c.nr == m) = true) : False := by
  simp only [nr, beq_iff_eq] at h; exact hm h.symm

theorem call_nr_and {c : Call} {m : Nat} {x : Bool} (nr : c.nr = 230) (hm : m ≠ 230)
    (h : (c.nr == m && x) = true) : False := by
  simp only [Bool.and_eq_true] at h; exact call_nr_ne nr hm h.1

theorem call_res_none {c : Call} {n : Int} (res : c.result = some n) (h : c.result = none) : False := by
  rw [res] at h; cases h

set_option maxHeartbeats 8000000 in
/-- While the session waits to reply, a completed PID-1 `clock_nanosleep` with result zero leaves
a valid monitor sending the reply frame. -/
theorem observe_release_zero {model : Model} {a : Monitor} {e : Edge} {c : Call} {k i r f}
    (h : DlOk a) (ph : a.session.phase = .waitingToReply k i r f)
    (hc : e.call = some c) (tid : c.tid = pid1) (nr : c.nr = 230) (res : c.result = some 0) :
    SendsIf f (wakeNext k i) (observe model a e) := by
  suffices key : ∀ S, SesDl S a → S.phase = .waitingToReply k i r f →
      SendsIf f (wakeNext k i) (observe model a e) from key _ ⟨rfl, h⟩ ph
  intro S h0 phS
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  rw [hc]
  repeat inv_have_step
  refine bind_forIn2 (P := SesDl S) _ _ _ _ h0 ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.inval
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    inv_jp2 (SesDl S)
    · intro r b hb
      refine bind_forIn2 (P := SesDl S) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.nsm phS raw
      · intro b hb
        repeat' (first
          | inv_have_small
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals (try simp only [Option.some.injEq] at *)
        all_goals (try subst_vars)
        all_goals first
          | exact SendsIf.inval _
          | (exfalso; apply call_tid_ne tid; assumption)
          | (exfalso; apply call_res_none res; assumption)
          | (exfalso; apply call_res_none' res; assumption)
          | (exfalso; apply call_nr_and nr (show (2 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (0 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (1 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply call_nr_ne nr (show (318 : Nat) ≠ 230 by decide); assumption)
          | (exfalso; apply Phase.noConfusion (release_phase_ne hb phS (p := .retryTruncate) ?_); assumption)
          | (apply requestStep_release' hb phS _ _ nr _ res <;> assumption)
          | (apply release_noActive hb phS; assumption)
          | (apply release_noAttempt hb phS <;> assumption)
          | (apply_assumption; done)
    · intro J hJ
      split
      · repeat inv_have_step
        first
          | exact hJ _ _ ⟨hb.ses, hb.ok.congr rfl rfl rfl and_left⟩
          | exact hJ _ _ ⟨hb.ses, hb.ok.congr rfl rfl rfl (fun v => and_left (and_left v))⟩
      · exact hJ _ _ hb

end ProvableZdr.Gate.Proof.Sub.SealSite
