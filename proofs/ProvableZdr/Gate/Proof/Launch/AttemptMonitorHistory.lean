import ProvableZdr.Gate.Contracts.Attempt.History
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Proof.Faithful.AttemptBoundaries

/-! # Pure monitor–lifetime sync and attempt window history

Relates `outstandingChild h` to the request monitor `monAt m h` on any valid trace,
and tracks attempt creation, active window, and monotone field evolution across edges.
Zero X86 or `MachineInv` dependencies. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-! ## Generic `forIn` / `have` helpers allowing a post-loop predicate `Q` distinct from `P` -/

theorem forIn_change {P Q : Monitor → Prop} {α : Type} (L : List α) (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor)
    (h0 : P init) (hb : ∀ x b, P b → P (ForInStep.value (body x b)))
    (hk : ∀ b, P b → Q (k b)) : Q (bind (forIn L init body) k) :=
  hk _ (inv_forIn L init body h0 hb)

theorem have_jp1_change {P Q : Monitor → Prop}
    {v : PUnit → Monitor → Id Monitor} {body : (PUnit → Monitor → Id Monitor) → Id Monitor}
    (hv : ∀ r b, P b → Q (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, P b → Q (J r b)) → Q (body J)) :
    Q (have J := v; body J) := hb v hv

theorem have_jp0_guard {P : Prop} {Q : Monitor → Prop}
    {v : PUnit → Id Monitor} {body : (PUnit → Id Monitor) → Id Monitor}
    (hv : P → ∀ r, Q (v r))
    (hb : ∀ J : PUnit → Id Monitor, (P → ∀ r, Q (J r)) → Q (body J)) :
    Q (have J := v; body J) := hb v hv

open Lean Meta Elab Tactic in
/-- Like `inv_have_step`, but switches the join-point's monitor precondition to `P`. -/
elab "change_jp1_step" p:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "change_jp1_step: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "change_jp1_step: not a have"
  let pExpr ← elabTerm p (some (← mkArrow (mkConst ``Monitor) (mkSort Level.zero)))
  let e ← mkAppOptM ``have_jp1_change #[some pExpr, some pred, some v, some body]
  replaceMainGoal (← g.apply e)

open Lean Meta Elab Tactic in
/-- Like `inv_have_step`, consuming outer `mdata` (e.g. from `split`). -/
elab "mon_have_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let .app pred arg := tgt | throwError "mon_have_step: expected a monitor predicate"
  let arg := arg.consumeMData
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "mon_have_step: not a have"
  let vty ← whnfR (← inferType v)
  let lemma ← match vty with
    | .forallE _ _ (.forallE _ _ _ _) _ => pure ``inv_have_jp1
    | .forallE _ _ _ _ => pure ``inv_have_jp0
    | _ => pure ``inv_have
  let e ← if lemma == ``inv_have then mkAppOptM lemma #[some pred, none, some v, some body]
    else mkAppOptM lemma #[some pred, some v, some body]
  replaceMainGoal (← g.apply e)

open Lean Meta Elab Tactic in
/-- Like `inv_ite_step`, consuming outer `mdata`. -/
elab "mon_ite_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let .app pred arg := tgt | throwError "mon_ite_step: expected a monitor predicate"
  let arg := arg.consumeMData
  unless arg.isAppOfArity ``ite 5 do throwError "mon_ite_step: not an if"
  let e ← mkAppOptM ``inv_ite #[some pred, some (arg.getArg! 1), some (arg.getArg! 2), some (arg.getArg! 3), some (arg.getArg! 4)]
  replaceMainGoal (← g.apply e)

open Lean Meta Elab Tactic in
/-- Like `inv_pure_step`, consuming outer `mdata`. -/
elab "mon_pure_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let .app pred arg := tgt | throwError "mon_pure_step: expected a monitor predicate"
  let arg := arg.consumeMData
  unless arg.isAppOfArity ``Pure.pure 4 do throwError "mon_pure_step: not pure"
  let e ← mkAppOptM ``inv_pure #[some pred, some (arg.getArg! 3)]
  replaceMainGoal (← g.apply e)

open Lean Meta Elab Tactic in
/-- Like `mon_have_step`, but guards the `fileStep` join point with `b.active.bind (b.attempts[·]?) = none`. -/
elab "obs_have_step" bTerm:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let .app pred arg := tgt | throwError "obs_have_step: expected a monitor predicate"
  let arg := arg.consumeMData
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "obs_have_step: not a have"
  let vty ← whnfR (← inferType v)
  let fileStepName := mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.fileStep
  let reqStepName := mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.requestStep
  if vty.isForall && !(match vty with | .forallE _ _ (.forallE _ _ _ _) _ => true | _ => false) &&
      (v.find? (fun e => e.isConstOf fileStepName)).isSome &&
      (v.find? (fun e => e.isConstOf reqStepName)).isNone then
    let pExpr ← elabTerm (← `(($bTerm : Monitor).active.bind (($bTerm : Monitor).attempts[·]?) = none)) (some (mkSort Level.zero))
    let e ← mkAppOptM ``have_jp0_guard #[some pExpr, some pred, some v, some body]
    replaceMainGoal (← g.apply e)
  else
    let lemma ← match vty with
      | .forallE _ _ (.forallE _ _ _ _) _ => pure ``inv_have_jp1
      | .forallE _ _ _ _ => pure ``inv_have_jp0
      | _ => pure ``inv_have
    let e ← if lemma == ``inv_have then mkAppOptM lemma #[some pred, none, some v, some body]
      else mkAppOptM lemma #[some pred, some v, some body]
    replaceMainGoal (← g.apply e)

/-! ## Part 1: `outstandingChild h = activeChild (monAt m h)` -/

/-- The child currently tracked as unwaited by the active attempt of monitor `a`. -/
def activeChild (a : Monitor) : Option Tid :=
  (a.active.bind (a.attempts[·]?)).bind fun q => if q.waited.isSome then none else q.child

private theorem activeChild_congr {a b : Monitor}
    (hact : b.active = a.active) (hatt : b.attempts = a.attempts) :
    activeChild b = activeChild a := by
  simp only [activeChild, hact, hatt]

private theorem activeChild_modifyAttempt {a : Monitor} {f : Attempt → Attempt}
    (hchild : ∀ q, (f q).child = q.child) (hwaited : ∀ q, (f q).waited = q.waited) :
    activeChild (ModifyAttempt a f) = activeChild a := by
  unfold activeChild
  rw [modifyAttempt_active]
  cases hact : a.active with
  | none => rfl
  | some i =>
    simp only [Option.bind_some, modifyAttempt_get, hact, ite_true]
    cases hget : a.attempts[i]? with
    | none => rfl
    | some q => simp [hchild q, hwaited q]

private theorem activeChild_acceptBytes (a : Monitor) (bs : ByteArray) :
    activeChild (acceptBytes a bs) = activeChild a := by
  unfold acceptBytes
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | rfl
    | exact activeChild_congr rfl rfl
    | exact activeChild_modifyAttempt (fun _ => rfl) (fun _ => rfl)

private theorem activeChild_of_push (a b : Monitor) (i : Nat)
    (hnone : activeChild a = none) (hact : b.active = some i)
    (hatt : b.attempts = a.attempts.push {beginAt := a.pos}) (hi : i = a.attempts.size) :
    activeChild b = activeChild a := by
  subst hi
  rw [hnone]
  simp [activeChild, hact, hatt, Array.getElem?_push]

/-- True on every `Input` constructor except `.sent`. -/
abbrev NonSent : Input → Prop
  | .sent _ => False
  | _ => True

/-- Any non-`.sent` feed preserves `activeChild` unconditionally (no `MInv` needed). -/
private theorem activeChild_feed_non_sent (a : Monitor) (input : Input)
    (hns : NonSent input) : activeChild (Feed a input) = activeChild a := by
  rw [feed_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | rfl
    | exact activeChild_congr rfl rfl
    | exact hns.elim
    | (have h1 : activeChild a = none := by
         simp [activeChild, Option.isNone_iff_eq_none.mp ‹a.active.isNone = true›]
       exact activeChild_of_push a _ _ h1 rfl rfl (by simpa using ‹¬ (_ != a.attempts.size) = true›))

/-- Under `MInv a`, every `feed` (including `.sent`) preserves `activeChild`. -/
private theorem activeChild_feed {a : Monitor} (h : MInv a) (input : Input) :
    activeChild (Feed a input) = activeChild a := by
  have hsend : ∀ f next, a.session.phase = .sending f next → activeChild a = none := by
    intro f next hph
    unfold activeChild
    cases hact : a.active with
    | none => rfl
    | some i =>
      obtain ⟨q, hq, hpok⟩ := h.active i hact
      rw [hph] at hpok
      simp only [Option.bind_some, hq]
      cases hc : q.child with
      | none => simp
      | some tid =>
        have hpost := hpok.2.2.1 (by simp [hc])
        simp [hpost.1.2.2.2.1]
  rw [feed_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | rfl
    | exact activeChild_congr rfl rfl
    | (have h1 : activeChild a = none := by
         simp [activeChild, Option.isNone_iff_eq_none.mp ‹a.active.isNone = true›]
       exact activeChild_of_push a _ _ h1 rfl rfl (by simpa using ‹¬ (_ != a.attempts.size) = true›))
    | (have h1 : activeChild a = none := hsend _ _ ‹_›
       exact activeChild_of_push a _ _ h1 rfl rfl (by simpa using ‹¬ (_ != a.attempts.size) = true›))
    | (have h1 : activeChild a = none := hsend _ _ ‹_›
       rw [h1]; simp [activeChild])

private theorem activeChild_fileStep (a : Monitor) (e : Edge) (c : Call) (n : Int) :
    activeChild (FileStep a e c n) = activeChild a := by
  rw [fileStep_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | rfl
    | exact activeChild_congr rfl rfl
    | exact activeChild_feed_non_sent _ _ trivial

private theorem childAfter_other_nr {child : Option Tid} {e : Edge} {c : Call}
    (hcall : e.call = some c) (hnr57 : c.nr ≠ 57) (hnr61 : c.nr ≠ 61) :
    childAfter child e = child := by
  unfold childAfter
  rw [hcall]
  dsimp only
  split
  · rfl
  · cases c.result <;> simp [hnr57, hnr61]

private def ActiveStay (old : Option Tid) (b : Monitor) : Prop :=
  MInv b ∧ activeChild b = old

private structure ActiveTarget (old : Option Tid) (e : Edge) (b : Monitor) : Prop where
  ok : b.valid = true → activeChild b = childAfter old e

private theorem activeTarget_invalid {old : Option Tid} {e : Edge} {b : Monitor}
    (hf : b.valid = false) : ActiveTarget old e b :=
  ⟨fun hv => Bool.noConfusion (hf.symm.trans hv)⟩

private theorem activeTarget_self {old : Option Tid} {e : Edge} {a : Monitor}
    (heq : childAfter old e = activeChild a) : ActiveTarget old e a :=
  ⟨fun _ => heq.symm⟩

private theorem activeTarget_feed_ns {old : Option Tid} {e : Edge} {a : Monitor} {inp : Input}
    (heq : childAfter old e = activeChild a) (hns : NonSent inp) :
    ActiveTarget old e (Feed a inp) :=
  ⟨fun _ => (activeChild_feed_non_sent a inp hns).trans heq.symm⟩

private theorem activeTarget_mod {old : Option Tid} {e : Edge} {a : Monitor} {f : Attempt → Attempt}
    (heq : childAfter old e = activeChild a)
    (hc : ∀ q, (f q).child = q.child) (hw : ∀ q, (f q).waited = q.waited) :
    ActiveTarget old e (ModifyAttempt a f) :=
  ⟨fun _ => (activeChild_modifyAttempt hc hw).trans heq.symm⟩

private theorem activeTarget_feed_mod_ns {old : Option Tid} {e : Edge} {a : Monitor}
    {f : Attempt → Attempt} {inp : Input}
    (heq : childAfter old e = activeChild a)
    (hc : ∀ q, (f q).child = q.child) (hw : ∀ q, (f q).waited = q.waited)
    (hns : NonSent inp) :
    ActiveTarget old e (Feed (ModifyAttempt a f) inp) :=
  ⟨fun _ => (activeChild_feed_non_sent _ inp hns).trans
    ((activeChild_modifyAttempt hc hw).trans heq.symm)⟩

private theorem activeTarget_feed_congr_mod_ns {old : Option Tid} {e : Edge} {a : Monitor}
    {f : Attempt → Attempt} {inp : Input} {tk : Bool}
    (heq : childAfter old e = activeChild a)
    (hc : ∀ q, (f q).child = q.child) (hw : ∀ q, (f q).waited = q.waited)
    (hns : NonSent inp) :
    ActiveTarget old e (Feed {ModifyAttempt a f with terminalKill := tk} inp) :=
  ⟨fun _ => (activeChild_feed_non_sent _ inp hns).trans
    ((activeChild_congr (a := ModifyAttempt a f) rfl rfl).trans
      ((activeChild_modifyAttempt hc hw).trans heq.symm))⟩

private theorem activeTarget_of_jp {old : Option Tid} {e : Edge} {J : PUnit → Id Monitor}
    {r : PUnit} (hJ : ∀ r, ActiveTarget old e (J r)) : ActiveTarget old e (J r) :=
  hJ r

set_option maxHeartbeats 400000 in
private theorem activeChild_requestStep {a : Monitor} {q : Attempt} {e : Edge} {c : Call}
    {n : Int} {i : Nat} (h : MInv a)
    (hact : a.active = some i) (hget : a.attempts[i]? = some q)
    (hcall : e.call = some c) (hwho : c.tid = pid1) (hres : c.result = some n) :
    ActiveTarget (activeChild a) e (RequestStep a q e c n) := by
  have hgood := h.good i q hget
  have hcur : activeChild a = if q.waited.isSome then none else q.child := by
    simp [activeChild, hact, hget]
  rw [requestStep_def]
  generalize requestDeadlines = rd
  unfold Id.run
  mon_have_step
  split
  · -- 293
    rename_i hnr
    have hother := childAfter_other_nr (child := activeChild a) hcall (by omega) (by omega)
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact activeTarget_invalid rfl
      | (with_reducible apply activeTarget_mod hother; intro _; rfl; intro _; rfl)
  · -- 228
    rename_i hnr
    have hother := childAfter_other_nr (child := activeChild a) hcall (by omega) (by omega)
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact activeTarget_invalid rfl
      | (with_reducible apply activeTarget_feed_mod_ns hother; intro _; rfl; intro _; rfl; exact trivial)
      | (with_reducible apply activeTarget_feed_ns hother; exact trivial)
  · -- 57
    rename_i h57
    dsimp only [pure]
    split
    · split
      · exact activeTarget_invalid rfl
      · rename_i hguard
        refine ⟨fun _ => ?_⟩
        have hchildNone : q.child = none := child_none_of hguard
        have hwaitNone : q.waited = none := hgood.2.2.2.2 hchildNone
        rw [activeChild_feed_non_sent _ _ trivial]
        unfold activeChild childAfter
        rw [modifyAttempt_active, hact, hcall]
        dsimp only
        rw [hwho, h57, hres]
        simp only [Option.bind_some, modifyAttempt_get, hact, ite_true, hget, Option.map_some,
          hchildNone, hwaitNone, Option.isSome_none, Bool.false_eq_true, ite_false, ne_eq,
          not_true_eq_false]
    · exact activeTarget_invalid rfl
  · -- 230
    rename_i hnr
    have hother := childAfter_other_nr (child := activeChild a) hcall (by omega) (by omega)
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact activeTarget_invalid rfl
      | with_reducible exact activeTarget_self hother
      | (with_reducible apply activeTarget_feed_mod_ns hother; intro _; rfl; intro _; rfl; exact trivial)
      | (with_reducible apply activeTarget_feed_ns hother; exact trivial)
  · -- 62
    rename_i hnr
    have hother := childAfter_other_nr (child := activeChild a) hcall (by omega) (by omega)
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact activeTarget_invalid rfl
      | (with_reducible apply activeTarget_mod hother; intro _; rfl; intro _; rfl)
      | (with_reducible apply activeTarget_feed_congr_mod_ns hother; intro _; rfl; intro _; rfl; exact trivial)
  · -- 61
    rename_i h61
    dsimp only [pure]
    split
    · rename_i hneg
      refine ⟨fun _ => ?_⟩
      rw [activeChild_feed_non_sent _ _ trivial,
        activeChild_modifyAttempt (f := fun x => {x with waitFailed := true}) (fun _ => rfl) (fun _ => rfl)]
      unfold childAfter
      rw [hcall]; dsimp only; rw [hwho, h61, hres]
      simp only [ne_eq, not_true_eq_false, ite_false]
      cases ha : activeChild a with
      | none => rfl
      | some tid =>
        have hne : n ≠ Int.ofNat tid.val := by rw [Int.ofNat_eq_natCast]; omega
        dsimp only
        rw [ite_eq_right (fun h => hne h.1)]
    · split
      · rename_i tid hchild
        split
        · rename_i hbad
          refine ⟨fun _ => ?_⟩
          rw [activeChild_feed_non_sent _ _ trivial]
          unfold childAfter
          rw [hcall]; dsimp only; rw [hwho, h61, hres]
          simp only [ne_eq, not_true_eq_false, ite_false]
          rw [hcur, hchild]
          cases hw : q.waited with
          | some _ => simp
          | none =>
            have hnot : ¬ (n = Int.ofNat tid.val ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg3 = 0) := by
              intro ⟨h1, h2, h3⟩; simp [h1, h2, h3] at hbad
            simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
            rw [ite_eq_right hnot]
        · rename_i hok
          obtain ⟨hn, ha1, ha3⟩ := wait_args hok
          split
          · refine ⟨fun _ => ?_⟩
            unfold activeChild childAfter
            rw [modifyAttempt_active, hact, hcall]; dsimp only; rw [hwho, h61, hres]
            simp only [Option.bind_some, modifyAttempt_get, hact, ite_true, hget, Option.map_some,
              Option.isSome_some, ite_true, ne_eq, not_true_eq_false, ite_false]
            rw [hchild]
            cases hw : q.waited with
            | some _ => simp
            | none => simp [hn, ha1, ha3]
          · exact activeTarget_invalid rfl
      · exact activeTarget_invalid rfl
  · -- 0
    rename_i hnr
    have hother := childAfter_other_nr (child := activeChild a) hcall (by omega) (by omega)
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact activeTarget_invalid rfl
      | with_reducible exact activeTarget_self hother
      | (with_reducible apply activeTarget_feed_mod_ns hother; intro _; rfl; intro _; rfl; exact trivial)
      | (with_reducible apply activeTarget_feed_ns hother; exact trivial)
      | (with_reducible apply activeTarget_mod hother; intro _; rfl; intro _; rfl)
  · -- 1
    rename_i hnr
    have hother := childAfter_other_nr (child := activeChild a) hcall (by omega) (by omega)
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact activeTarget_invalid rfl
      | with_reducible exact activeTarget_self hother
      | (with_reducible apply activeTarget_feed_mod_ns hother; intro _; rfl; intro _; rfl; exact trivial)
      | (with_reducible apply activeTarget_mod hother; intro _; rfl; intro _; rfl)
      | (with_reducible apply activeTarget_of_jp; assumption)
  · -- 3
    rename_i hnr
    have hother := childAfter_other_nr (child := activeChild a) hcall (by omega) (by omega)
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact activeTarget_invalid rfl
      | with_reducible exact activeTarget_self hother
      | (with_reducible apply activeTarget_feed_mod_ns hother; intro _; rfl; intro _; rfl; exact trivial)
      | (with_reducible apply activeTarget_mod hother; intro _; rfl; intro _; rfl)
      | (with_reducible apply activeTarget_of_jp; assumption)
  · -- other
    rename_i _ _ h57 _ _ h61 _ _ _
    mon_pure_step
    exact activeTarget_self (childAfter_other_nr (child := activeChild a) hcall h57 h61)

private theorem activeTarget_of_none {old : Option Tid} {e : Edge} {b : Monitor}
    (hs : ActiveStay old b) (hc : ∀ c, e.call = some c → False) : ActiveTarget old e b := by
  have hnone : e.call = none := by
    cases h : e.call with
    | none => rfl
    | some c => exact (hc c h).elim
  exact ⟨fun _ => hs.2.trans (by simp [childAfter, hnone])⟩

private theorem activeTarget_of_child {old : Option Tid} {e : Edge} {b : Monitor} {c : Call}
    (hs : ActiveStay old b) (hc : e.call = some c) (hne : (c.tid != pid1) = true) :
    ActiveTarget old e b :=
  ⟨fun _ => hs.2.trans (by simp [childAfter, hc, show c.tid ≠ pid1 by simpa using hne])⟩

private theorem activeTarget_of_child_valid {old : Option Tid} {e : Edge} {b : Monitor} {c : Call}
    (hs : ActiveStay old b) (hc : e.call = some c) (hne : (c.tid != pid1) = true) (v : Bool) :
    ActiveTarget old e {b with valid := v} :=
  ⟨fun _ => (activeChild_congr (a := b) rfl rfl).trans
    (hs.2.trans (by simp [childAfter, hc, show c.tid ≠ pid1 by simpa using hne]))⟩

private theorem activeTarget_of_noRes {old : Option Tid} {e : Edge} {b : Monitor} {c : Call}
    (hs : ActiveStay old b) (hc : e.call = some c) (hr : ∀ k, c.result = some k → False) :
    ActiveTarget old e b := by
  have hnone : c.result = none := by
    cases h : c.result with
    | none => rfl
    | some k => exact (hr k h).elim
  exact ⟨fun _ => hs.2.trans (by simp [childAfter, hc, hnone])⟩

private theorem activeTarget_of_req {old : Option Tid} {e : Edge} {b : Monitor} {q : Attempt}
    {c : Call} {n : Int} {i : Nat} (hs : ActiveStay old b)
    (hact : b.active = some i) (hget : b.attempts[i]? = some q)
    (hcall : e.call = some c) (hwho : ¬(c.tid != pid1) = true) (hres : c.result = some n) :
    ActiveTarget old e (RequestStep b q e c n) := by
  rw [← hs.2]
  exact activeChild_requestStep hs.1 hact hget hcall (by simpa using hwho) hres

private theorem activeTarget_of_fileStep_bind {old : Option Tid} {e : Edge} {b : Monitor}
    {c : Call} {n : Int} (hs : ActiveStay old b) (hc : e.call = some c)
    (hnone : b.active.bind (b.attempts[·]?) = none)
    (hg : ¬((c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) && (b.active.bind (b.attempts[·]?)).isNone) = true) :
    ActiveTarget old e (FileStep b e c n) := by
  have h57 : c.nr ≠ 57 := fun h => hg (by simp [h, hnone])
  have h61 : c.nr ≠ 61 := fun h => hg (by simp [h, hnone])
  exact ⟨fun _ => (activeChild_fileStep b e c n).trans (hs.2.trans (childAfter_other_nr hc h57 h61).symm)⟩

private theorem activeTarget_of_jp_none {old : Option Tid} {e : Edge} {b : Monitor}
    {J : PUnit → Id Monitor} {r : PUnit}
    (hJ : b.active.bind (b.attempts[·]?) = none → ∀ r, ActiveTarget old e (J r))
    (hact : ∀ i, b.active = some i → False) : ActiveTarget old e (J r) := by
  have hnone : b.active = none := by
    cases h : b.active with
    | none => rfl
    | some i => exact (hact i h).elim
  exact hJ (by simp [hnone]) r

private theorem activeTarget_of_jp_oob {old : Option Tid} {e : Edge} {b : Monitor}
    {J : PUnit → Id Monitor} {r : PUnit} {i : Nat}
    (hJ : b.active.bind (b.attempts[·]?) = none → ∀ r, ActiveTarget old e (J r))
    (hact : b.active = some i) (hget : ∀ q, b.attempts[i]? = some q → False) :
    ActiveTarget old e (J r) := by
  have hnone : b.attempts[i]? = none := by
    cases h : b.attempts[i]? with
    | none => rfl
    | some q => exact (hget q h).elim
  exact hJ (by simp [hact, hnone]) r

private theorem activeTarget_of_other_feed_ns {old : Option Tid} {e : Edge} {b : Monitor}
    {c : Call} {inp : Input} (hs : ActiveStay old b) (hc : e.call = some c)
    (h57 : c.nr ≠ 57) (h61 : c.nr ≠ 61) (hns : NonSent inp) :
    ActiveTarget old e (Feed b inp) :=
  ⟨fun _ => (activeChild_feed_non_sent b inp hns).trans
    (hs.2.trans (childAfter_other_nr hc h57 h61).symm)⟩

private theorem activeTarget_of_trunc1 {old : Option Tid} {e : Edge} {b : Monitor}
    {c : Call} {ta : Bool} {rr : Nat} {v : Bool} {inp : Input}
    (hs : ActiveStay old b) (hc : e.call = some c)
    (hnr : (c.nr == 2 && c.args.arg2 == 0x80201) = true) (hns : NonSent inp) :
    ActiveTarget old e (Feed {b with truncateAttempted := ta, retryRemaining := rr, valid := v} inp) := by
  have h2 : c.nr = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hnr).1
  exact ⟨fun _ => (activeChild_feed_non_sent _ inp hns).trans
    ((activeChild_congr (a := b) rfl rfl).trans
      (hs.2.trans (childAfter_other_nr hc (by omega) (by omega)).symm))⟩

private theorem activeTarget_of_trunc2 {old : Option Tid} {e : Edge} {b : Monitor}
    {c : Call} {ta : Bool} {rr : Nat} {v : Bool} {inp1 inp2 : Input}
    (hs : ActiveStay old b) (hc : e.call = some c)
    (hnr : (c.nr == 2 && c.args.arg2 == 0x80201) = true)
    (hns1 : NonSent inp1) (hns2 : NonSent inp2) :
    ActiveTarget old e (Feed {(Feed b inp1) with truncateAttempted := ta, retryRemaining := rr, valid := v} inp2) := by
  have h2 : c.nr = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hnr).1
  exact ⟨fun _ => (activeChild_feed_non_sent _ inp2 hns2).trans
    ((activeChild_congr (a := Feed b inp1) rfl rfl).trans
      ((activeChild_feed_non_sent b inp1 hns1).trans
        (hs.2.trans (childAfter_other_nr hc (by omega) (by omega)).symm)))⟩

private theorem activeTarget_of_other_feed_sent {old : Option Tid} {e : Edge} {b : Monitor}
    {c : Call} {v : Bool} {inp : Input} (hs : ActiveStay old b) (hc : e.call = some c)
    (hnr : (c.nr == 1) = true) :
    ActiveTarget old e (Feed {b with valid := v} inp) := by
  have h1 : c.nr = 1 := beq_iff_eq.mp hnr
  exact ⟨fun _ => (activeChild_feed (a := {b with valid := v}) (hs.1.congr rfl rfl rfl) inp).trans
    (hs.2.trans (childAfter_other_nr hc (by omega) (by omega)).symm)⟩

private theorem activeTarget_of_retry_self {old : Option Tid} {e : Edge} {b : Monitor}
    {c : Call} {rr : Nat} (hs : ActiveStay old b) (hc : e.call = some c)
    (hnr : (c.nr == 230) = true) :
    ActiveTarget old e {b with retryRemaining := rr} := by
  have h230 : c.nr = 230 := beq_iff_eq.mp hnr
  exact ⟨fun _ => (activeChild_congr (a := b) rfl rfl).trans
    (hs.2.trans (childAfter_other_nr hc (by omega) (by omega)).symm)⟩

private theorem activeTarget_of_retry_valid {old : Option Tid} {e : Edge} {b : Monitor}
    {c : Call} {rr : Nat} {v : Bool} (hs : ActiveStay old b) (hc : e.call = some c)
    (hnr : (c.nr == 230) = true) :
    ActiveTarget old e {b with retryRemaining := rr, valid := v} := by
  have h230 : c.nr = 230 := beq_iff_eq.mp hnr
  exact ⟨fun _ => (activeChild_congr (a := b) rfl rfl).trans
    (hs.2.trans (childAfter_other_nr hc (by omega) (by omega)).symm)⟩

private theorem activeTarget_of_eintr {old : Option Tid} {e : Edge} {b : Monitor}
    {c : Call} (hs : ActiveStay old b) (hc : e.call = some c) (hnr : (c.nr == 0) = true) :
    ActiveTarget old e b := by
  have h0 : c.nr = 0 := beq_iff_eq.mp hnr
  exact ⟨fun _ => hs.2.trans (childAfter_other_nr hc (by omega) (by omega)).symm⟩

private theorem nr_ne_of_beq {c : Call} {k m : Nat} (h : (c.nr == k) = true) (hne : k ≠ m) :
    c.nr ≠ m := by
  have hk : c.nr = k := beq_iff_eq.mp h
  omega

set_option maxHeartbeats 400000 in
private theorem activeChild_observe {m : Model} {a : Monitor} {e : Edge}
    (h : MInv a) (hv : (observe m a e).valid = true) :
    activeChild (observe m a e) = childAfter (activeChild a) e := by
  suffices hmain : ActiveTarget (activeChild a) e (observe m a e) from hmain.ok hv
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine forIn_change (P := ActiveStay (activeChild a)) (Q := ActiveTarget (activeChild a) e) _ _ _ _ ⟨h, rfl⟩ ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact ⟨hb.1.congr rfl rfl rfl, hb.2⟩
      | exact ⟨hb.1.acceptBytes _, (activeChild_acceptBytes b _).trans hb.2⟩
  · intro b hb
    inv_have_step
    split
    change_jp1_step (ActiveStay (activeChild a))
    · intro r b hb
      refine forIn_change (P := ActiveStay (activeChild a)) (Q := ActiveTarget (activeChild a) e) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact ⟨hb'.1.feed_harmless (input := .nsm raw) trivial,
          (activeChild_feed_non_sent b' (.nsm raw) trivial).trans hb'.2⟩
      · intro b hb
        repeat' (first
          | obs_have_step b
          | mon_ite_step
          | mon_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact activeTarget_invalid rfl
          | (apply activeTarget_of_none hb; assumption; done)
          | (apply activeTarget_of_child hb <;> assumption; done)
          | (apply activeTarget_of_child_valid hb <;> assumption; done)
          | (apply activeTarget_of_noRes hb <;> assumption; done)
          | (apply activeTarget_of_req hb <;> assumption; done)
          | (apply activeTarget_of_fileStep_bind hb <;> assumption; done)
          | (apply activeTarget_of_jp_none <;> assumption; done)
          | (apply activeTarget_of_jp_oob <;> assumption; done)
          | (apply activeTarget_of_trunc1 hb <;> first | assumption | exact trivial; done)
          | (apply activeTarget_of_trunc2 hb <;> first | assumption | exact trivial; done)
          | (apply activeTarget_of_other_feed_sent hb <;> assumption; done)
          | (apply activeTarget_of_retry_self hb <;> assumption; done)
          | (apply activeTarget_of_retry_valid hb <;> assumption; done)
          | (apply activeTarget_of_eintr hb <;> assumption; done)
          | (apply activeTarget_of_other_feed_ns hb <;>
               first | assumption | exact trivial | (apply nr_ne_of_beq (by assumption); decide); done)
          | (apply_assumption; done)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ ⟨hb.1.congr rfl rfl rfl, hb.2⟩
      · exact hJ _ _ hb

/-- On any trace with a valid monitor, `outstandingChild h` equals `activeChild (monAt m h)`. -/
theorem outstandingChild_eq_active (m : Model) (h : List Edge)
    (hv : (monAt m h).valid = true) :
    outstandingChild h = activeChild (monAt m h) := by
  suffices ∀ (es : List Edge) (pre : List Edge) (a : Monitor),
      a = monAt m pre →
      MInv a →
      outstandingChild pre = activeChild a →
      (es.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) a).valid = true →
      outstandingChild (pre ++ es) =
        activeChild (es.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) a) by
    simpa [monAt, monitor] using this h [] {} rfl empty_inv rfl hv
  intro es
  induction es with
  | nil => intro pre a _ _ heq _; simpa using heq
  | cons e rest ih =>
    intro pre a ha hminv heq hvrest
    have hstepv : (observe m a e).valid = true := by
      cases hvo : (observe m a e).valid with
      | true => rfl
      | false =>
        have hfold : ∀ (xs : List Edge) (x : Monitor), x.valid = false →
            (xs.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) x).valid = false := by
          intro xs; induction xs with
          | nil => intro x hx; exact hx
          | cons y ys ihy => intro x hx; exact ihy _ (observe_valid_false m x y hx)
        have hbad := hfold rest {(observe m a e) with pos := a.pos + 1} hvo
        simp only [List.foldl_cons] at hvrest
        rw [hvrest] at hbad; cases hbad
    have hnext_eq : {(observe m a e) with pos := a.pos + 1} = monAt m (pre ++ [e]) := by
      rw [ha]; simp [monAt, monitor, List.foldl_append]
    have hnext_minv : MInv {(observe m a e) with pos := a.pos + 1} :=
      (hminv.observe (model := m) (e := e)).congr rfl rfl rfl
    have hnext_child : outstandingChild (pre ++ [e]) = activeChild {(observe m a e) with pos := a.pos + 1} := by
      rw [outstandingChild_snoc, heq]
      exact (activeChild_observe hminv hstepv).symm
    have hfin := ih (pre ++ [e]) {(observe m a e) with pos := a.pos + 1} hnext_eq hnext_minv hnext_child hvrest
    simpa [List.append_assoc] using hfin

/-! ## Part 2: `WindowInv`, terminal phases, `LoopStay`, and `StepEvo` -/

/-- Unconditional attempt-window invariant held throughout `observe` (with `a.pos = p`). -/
structure WindowInv (p : Nat) (a : Monitor) : Prop where
  pos_eq : a.pos = p
  open_iff : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → (q.finishAt = none ↔ a.active = some i)
  active_lt : ∀ (i : Nat), a.active = some i → i < a.attempts.size
  bounds : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q →
    q.beginAt ≤ p ∧ ∀ f, q.finishAt = some f → q.beginAt ≤ f ∧ f ≤ p
  pipes_le : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q → q.pipes.size ≤ 3

/-- Between edges (`monAt m h`), every recorded `beginAt` and `finishAt` is strictly `< p`. -/
structure StrictWindowInv (p : Nat) (a : Monitor) : Prop where
  win : WindowInv p a
  lt : ∀ (i : Nat) (q : Attempt), a.attempts[i]? = some q →
    q.beginAt < p ∧ ∀ f, q.finishAt = some f → f < p

theorem WindowInv.empty : WindowInv 0 ({} : Monitor) :=
  ⟨rfl, by simp, by simp, by simp, by simp⟩

theorem StrictWindowInv.empty : StrictWindowInv 0 ({} : Monitor) :=
  ⟨WindowInv.empty, by simp⟩

theorem WindowInv.congr {p : Nat} {a b : Monitor} (h : WindowInv p a)
    (hatt : b.attempts = a.attempts) (hact : b.active = a.active) (hpos : b.pos = a.pos) :
    WindowInv p b := by
  refine ⟨hpos.trans h.pos_eq, ?_, ?_, ?_, ?_⟩
  · intro i q hq; rw [hatt] at hq; rw [hact]; exact h.open_iff i q hq
  · intro i hi; rw [hact] at hi; rw [hatt]; exact h.active_lt i hi
  · intro i q hq; rw [hatt] at hq; exact h.bounds i q hq
  · intro i q hq; rw [hatt] at hq; exact h.pipes_le i q hq

theorem WindowInv.inc_pos {p : Nat} {a : Monitor} (h : WindowInv p a) :
    StrictWindowInv (p + 1) {a with pos := p + 1} := by
  refine ⟨⟨rfl, h.open_iff, h.active_lt, ?_, h.pipes_le⟩, ?_⟩
  · intro i q hq
    obtain ⟨hb, hf⟩ := h.bounds i q hq
    exact ⟨by omega, fun f hfe => by
      obtain ⟨h1, h2⟩ := hf f hfe; exact ⟨h1, by omega⟩⟩
  · intro i q hq
    obtain ⟨hb, hf⟩ := h.bounds i q hq
    exact ⟨by omega, fun f hfe => by
      obtain ⟨_, h2⟩ := hf f hfe; omega⟩

private theorem WindowInv.modifyAttempt {p : Nat} {a : Monitor} {f : Attempt → Attempt}
    (h : WindowInv p a)
    (hbf : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt)
    (hp : ∀ i q, a.active = some i → a.attempts[i]? = some q → (f q).pipes.size ≤ 3) :
    WindowInv p (ModifyAttempt a f) := by
  have hsz : (ModifyAttempt a f).attempts.size = a.attempts.size := by
    rw [modifyAttempt_def]; split <;> simp
  have hpos : (ModifyAttempt a f).pos = a.pos := by rw [modifyAttempt_def]; split <;> rfl
  refine ⟨hpos.trans h.pos_eq, ?_, ?_, ?_, ?_⟩
  · intro i q hq
    rw [modifyAttempt_active]
    rw [modifyAttempt_get] at hq
    split at hq
    · obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [(hbf old).2]
      exact h.open_iff i old hold
    · exact h.open_iff i q hq
  · intro i hi
    rw [modifyAttempt_active] at hi
    rw [hsz]; exact h.active_lt i hi
  · intro i q hq
    rw [modifyAttempt_get] at hq
    split at hq
    · obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [(hbf old).1, (hbf old).2]
      exact h.bounds i old hold
    · exact h.bounds i q hq
  · intro i q hq
    rw [modifyAttempt_get] at hq
    split at hq
    · rename_i hact
      obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact hp i old hact hold
    · exact h.pipes_le i q hq

private theorem WindowInv.modifyAttempt_samePipes {p : Nat} {a : Monitor} {f : Attempt → Attempt}
    (h : WindowInv p a)
    (hbf : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt)
    (hp : ∀ q, (f q).pipes = q.pipes) : WindowInv p (ModifyAttempt a f) :=
  h.modifyAttempt hbf (fun i q _ hq => by rw [hp q]; exact h.pipes_le i q hq)

private theorem WindowInv.acceptBytes {p : Nat} {a : Monitor} (h : WindowInv p a) (bs : ByteArray) :
    WindowInv p (Spec.Gate.acceptBytes a bs) := by
  unfold Spec.Gate.acceptBytes
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | (refine WindowInv.modifyAttempt_samePipes ?_ (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
       exact h.congr rfl rfl rfl)

private theorem WindowInv.close_active {p : Nat} {a : Monitor} (h : WindowInv p a) :
    WindowInv p {ModifyAttempt a (fun q => {q with finishAt := some a.pos}) with active := none} := by
  have hpos : (ModifyAttempt a (fun q => {q with finishAt := some a.pos})).pos = a.pos := by
    rw [modifyAttempt_def]; split <;> rfl
  refine ⟨hpos.trans h.pos_eq, ?_, by simp, ?_, ?_⟩
  · intro i q hq
    change (ModifyAttempt a (fun q => {q with finishAt := some a.pos})).attempts[i]? = some q at hq
    rw [modifyAttempt_get] at hq
    split at hq
    · obtain ⟨old, _, rfl⟩ := Option.map_eq_some_iff.mp hq
      simp
    · rename_i hne
      have hne_none : q.finishAt ≠ none := fun hn => hne ((h.open_iff i q hq).mp hn)
      simp [hne_none]
  · intro i q hq
    change (ModifyAttempt a (fun q => {q with finishAt := some a.pos})).attempts[i]? = some q at hq
    rw [modifyAttempt_get] at hq
    split at hq
    · obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨hb, _⟩ := h.bounds i old hold
      exact ⟨hb, fun f hf => by cases hf; exact ⟨by rw [h.pos_eq]; exact hb, by rw [h.pos_eq]; exact Nat.le_refl _⟩⟩
    · exact h.bounds i q hq
  · intro i q hq
    change (ModifyAttempt a (fun q => {q with finishAt := some a.pos})).attempts[i]? = some q at hq
    rw [modifyAttempt_get] at hq
    split at hq
    · obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact h.pipes_le i old hold
    · exact h.pipes_le i q hq

private theorem WindowInv.push_new {p : Nat} {b : Monitor} {i : Nat}
    (hb : WindowInv p b) (hnone : b.active = none) (hi : i = b.attempts.size) :
    WindowInv p {b with active := some i, attempts := b.attempts.push {beginAt := b.pos}} := by
  subst hi
  refine ⟨hb.pos_eq, ?_, ?_, ?_, ?_⟩
  · intro j q hq
    change (b.attempts.push {beginAt := b.pos})[j]? = some q at hq
    rw [Array.getElem?_push] at hq
    split at hq
    · rename_i heq
      cases hq; simp [heq]
    · rename_i hne
      have hnf : q.finishAt ≠ none := fun hn => by
        have := (hb.open_iff j q hq).mp hn; rw [hnone] at this; cases this
      simp [Ne.symm hne, hnf]
  · intro j hj
    change some b.attempts.size = some j at hj
    cases hj
    simp
  · intro j q hq
    change (b.attempts.push {beginAt := b.pos})[j]? = some q at hq
    rw [Array.getElem?_push] at hq
    split at hq
    · cases hq; exact ⟨by rw [hb.pos_eq]; exact Nat.le_refl _, by simp⟩
    · exact hb.bounds j q hq
  · intro j q hq
    change (b.attempts.push {beginAt := b.pos})[j]? = some q at hq
    rw [Array.getElem?_push] at hq
    split at hq
    · cases hq; simp
    · exact hb.pipes_le j q hq

/-- While sending a `0x82` reply frame, the monitor has no buffered 8-byte wire frame.
    Guaranteed on every prefix of an `Invariant` trace by `SendPendingCut`. -/
def Send82Quiet (a : Monitor) : Prop :=
  ∀ f next, a.session.phase = .sending f next → f.kind = 0x82 → a.session.pending.size < 8

theorem send82Quiet_of_sendPending {m : Model} {h : List Edge}
    (hc : SendPendingCut m h) : Send82Quiet (monAt m h) := by
  intro f next hph _
  exact hc (by rw [hph]; intro hr; cases hr)

theorem send82Quiet_of_invariant {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) :
    ∀ k ≤ h.length, Send82Quiet (monAt installed (h.take k)) := by
  intro k hk
  by_cases hlt : k < h.length
  · cases hget : h[k]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
    | some e =>
      obtain ⟨_, pre⟩ := inv.prefix k e hget
      exact send82Quiet_of_sendPending pre.endpoint.memory.sendPending
  · have hkeq : k = h.length := by omega
    subst hkeq
    simpa [List.take_length] using send82Quiet_of_sendPending inv.endpoint.memory.sendPending

local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch as dispatch_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.rejectLoad as rejectLoad_def

private theorem send82Quiet_session_of_dispatch (s : Session) (f : Frame) :
    ∀ fr next, (Dispatch s f).phase = .sending fr next → fr.kind = 0x82 →
      (Dispatch s f).pending.size < 8 := by
  intro fr next hph hk
  rw [dispatch_def] at hph
  split at hph
  · cases hph
  · dsimp only at hph; split at hph
    · simp only [emit_def, rejectLoad_def, sendFrame_def] at hph; cases hph; cases hk
    · simp only [emit_def] at hph; cases hph
  · dsimp only at hph; split at hph
    · simp only [emit_def, rejectLoad_def, sendFrame_def] at hph; cases hph; cases hk
    · simp only [emit_def] at hph; cases hph
  · dsimp only at hph; split at hph
    · simp only [emit_def, sendFrame_def] at hph; cases hph; cases hk
    · simp only [emit_def] at hph; cases hph
  · split at hph
    · rw [pause_def] at hph; cases hph
    · rw [sendFrame_def, emit_def] at hph; cases hph; cases hk
  · rw [sendFrame_def, emit_def] at hph; cases hph; cases hk

private theorem send82Quiet_drain (fuel : Nat) (s : Session)
    (hs : ∀ fr next, s.phase = .sending fr next → fr.kind = 0x82 → s.pending.size < 8) :
    ∀ fr next, (Drain fuel s).phase = .sending fr next → fr.kind = 0x82 →
      (Drain fuel s).pending.size < 8 := by
  induction fuel generalizing s with
  | zero => rw [drain_def]; exact hs
  | succ n ih =>
    rw [drain_def]
    dsimp only [Id.run, pure]
    split
    · exact hs
    · split
      · intro fr next hph
        rw [pause_def] at hph; cases hph
      · split
        · exact hs
        · exact ih _ (send82Quiet_session_of_dispatch _ _)

private theorem send82Quiet_step_nsm {s : Session} (raw : ByteArray)
    (hs : ∀ fr next, s.phase = .sending fr next → fr.kind = 0x82 → s.pending.size < 8) :
    ∀ fr next, (step s (.nsm raw)).phase = .sending fr next → fr.kind = 0x82 →
      (step s (.nsm raw)).pending.size < 8 := by
  unfold step
  apply send82Quiet_drain
  intro fr next hph hk
  rw [advance_def] at hph
  cases hsp : s.phase <;> rw [hsp] at hph <;> dsimp only at hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · cases hdoc : document raw with
    | none => simp only [hdoc, pause_def] at hph; cases hph
    | some doc => simp only [hdoc, sendFrame_def, emit_def] at hph; cases hph; cases hk
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
    rw [advance_def, hsp]; exact hs fr next hsp hk
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph
  · rw [hsp] at hph; cases hph

private theorem drain_of_pending_lt (fuel : Nat) (s : Session) (hlt : s.pending.size < 8) :
    Drain fuel s = s := by
  cases fuel with
  | zero => rw [drain_def]
  | succ n =>
    rw [drain_def]
    dsimp only [Id.run, pure]
    have hc : (!Reading s.phase || decide (s.pending.size < 8)) = true := by
      simp [hlt]
    simp [hc]

theorem sent_not_starting {s : Session} {f : Frame} {next : Phase} {complete : Bool}
    (hph : s.phase = .sending f next) (hnext : NextOk next) (hlt : s.pending.size < 8) :
    ∀ keys i, (step s (.sent complete)).phase ≠ .starting keys i := by
  intro keys i hst
  unfold step at hst
  have hadv : (Advance s (.sent complete)).pending.size < 8 ∧
      (∀ k j, (Advance s (.sent complete)).phase ≠ .starting k j) := by
    rw [advance_def, hph]
    cases complete with
    | false => simp [pause_def]
    | true =>
      dsimp only
      cases next with
      | ready _ _ =>
        refine ⟨?_, by simp⟩
        dsimp only
        split <;> simp [emit_def, hlt]
      | paused =>
        refine ⟨by simp [pause_def], by simp [pause_def]⟩
      | _ => cases hnext
  rw [drain_of_pending_lt _ _ hadv.1] at hst
  exact hadv.2 keys i hst

private theorem WindowInv.feed_non_sent {p : Nat} {a : Monitor} (h : WindowInv p a) (input : Input)
    (hns : NonSent input) : WindowInv p (Feed a input) := by
  rw [feed_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl
    | exact hns.elim
    | (rename_i i _ hnone hne
       have hnone' : a.active = none := Option.isNone_iff_eq_none.mp hnone
       have hi : i = a.attempts.size := by simpa using hne
       exact (h.congr (b := {a with session := step a.session input}) rfl rfl rfl).push_new hnone' hi)

private theorem WindowInv.feed_sent {p : Nat} {a : Monitor} (h : WindowInv p a) (hm : MInv a)
    (hsq : Send82Quiet a) (complete : Bool) : WindowInv p (Feed a (.sent complete)) := by
  rw [feed_def]
  simp only [Id.run, pure]
  have hclose : WindowInv p {ModifyAttempt {a with session := step a.session (.sent complete), sentBytes := 0}
      (fun q => {q with finishAt := some a.pos}) with active := none} :=
    (h.congr (b := {a with session := step a.session (.sent complete), sentBytes := 0}) rfl rfl rfl).close_active
  split
  · rename_i f next hph
    split
    · rename_i h82
      split
      · rename_i keys i hst
        split
        · split
          · exact hclose.congr rfl rfl rfl
          · rename_i hne
            cases hact : a.active with
            | none =>
              have hi : i = a.attempts.size := by simpa using hne
              have hpush := (h.congr (b := {a with session := step a.session (.sent complete), sentBytes := 0}) rfl rfl rfl).push_new hact hi
              exact hpush.congr rfl rfl (modifyAttempt_pos _ _)
            | some idx =>
              obtain ⟨q, _, hpok⟩ := hm.active idx hact
              rw [hph] at hpok
              have hk : f.kind = 0x82 := beq_iff_eq.mp h82
              exact (sent_not_starting hph hpok.2.1 (hsq f next hph hk) keys i hst).elim
        · exact hclose.congr rfl rfl rfl
      · exact hclose.congr rfl rfl rfl
    · repeat' split
      all_goals first
        | exact h.congr rfl rfl rfl
        | (rename_i i _ hnone hne
           have hnone' : a.active = none := Option.isNone_iff_eq_none.mp hnone
           have hi : i = a.attempts.size := by simpa using hne
           exact (h.congr (b := {a with session := step a.session (.sent complete), sentBytes := 0}) rfl rfl rfl).push_new hnone' hi)
  · repeat' split
    all_goals first
      | exact h.congr rfl rfl rfl
      | (rename_i i _ hnone hne
         have hnone' : a.active = none := Option.isNone_iff_eq_none.mp hnone
         have hi : i = a.attempts.size := by simpa using hne
         exact (h.congr (b := {a with session := step a.session (.sent complete)}) rfl rfl rfl).push_new hnone' hi)

private theorem WindowInv.fileStep {p : Nat} {a : Monitor} (h : WindowInv p a) (e : Edge) (c : Call) (n : Int) :
    WindowInv p (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact h
    | exact h.congr rfl rfl rfl
    | exact h.feed_non_sent _ trivial
    | (refine WindowInv.feed_non_sent ?_ _ trivial; exact h.congr rfl rfl rfl)

private theorem WindowInv.of_jp {p : Nat} {J : PUnit → Id Monitor} {r : PUnit}
    (hJ : ∀ r, WindowInv p (J r)) : WindowInv p (J r) := hJ r

private theorem WindowInv.mod_sp {p : Nat} {a : Monitor} {f : Attempt → Attempt} (h : WindowInv p a)
    (hbf : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt)
    (hp : ∀ q, (f q).pipes = q.pipes) : WindowInv p (ModifyAttempt a f) :=
  h.modifyAttempt_samePipes hbf hp

private theorem WindowInv.feed_mod_ns {p : Nat} {a : Monitor} {f : Attempt → Attempt} {inp : Input}
    (h : WindowInv p a)
    (hbf : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt)
    (hp : ∀ q, (f q).pipes = q.pipes) (hns : NonSent inp) :
    WindowInv p (Feed (ModifyAttempt a f) inp) :=
  (h.modifyAttempt_samePipes hbf hp).feed_non_sent inp hns

private theorem WindowInv.feed_congr_mod_ns {p : Nat} {a : Monitor} {f : Attempt → Attempt}
    {tk : Bool} {inp : Input} (h : WindowInv p a)
    (hbf : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt)
    (hp : ∀ q, (f q).pipes = q.pipes) (hns : NonSent inp) :
    WindowInv p (Feed {ModifyAttempt a f with terminalKill := tk} inp) := by
  refine WindowInv.feed_non_sent ?_ inp hns
  exact (h.modifyAttempt_samePipes hbf hp).congr rfl rfl rfl

set_option maxHeartbeats 400000 in
private theorem WindowInv.requestStep {p : Nat} {a : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    {i : Nat} (h : WindowInv p a) (hact : a.active = some i) (hget : a.attempts[i]? = some q) :
    WindowInv p (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  unfold Id.run
  mon_have_step
  split
  · -- 293
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | (apply WindowInv.mod_sp h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl)
      | (refine h.modifyAttempt (fun _ => ⟨rfl, rfl⟩) ?_
         intro j q' hj hq'
         rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'
         have hlt : q.pipes.size < 3 := by
           have hge := ‹¬(decide (q.pipes.size ≥ 3) || c.args.arg2 != 0x80000) = true›
           simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hge
           omega
         show (q.pipes.push _).size ≤ 3
         rw [Array.size_push]; omega)
  · -- 228
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | exact h.feed_non_sent _ trivial
      | (apply WindowInv.feed_mod_ns h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl; exact trivial)
  · -- 57
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | (apply WindowInv.feed_mod_ns h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl; exact trivial)
  · -- 230
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | exact h
      | exact h.feed_non_sent _ trivial
      | (apply WindowInv.feed_mod_ns h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl; exact trivial)
  · -- 62
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | (apply WindowInv.mod_sp h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl)
      | (apply WindowInv.feed_congr_mod_ns h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl; exact trivial)
  · -- 61
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | exact h.feed_non_sent _ trivial
      | (apply WindowInv.mod_sp h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl)
      | (apply WindowInv.feed_mod_ns h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl; exact trivial)
  · -- 0
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | exact h
      | exact h.feed_non_sent _ trivial
      | (apply WindowInv.mod_sp h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl)
      | (apply WindowInv.feed_mod_ns h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl; exact trivial)
  · -- 1
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | exact h
      | (apply WindowInv.mod_sp h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl)
      | (apply WindowInv.feed_mod_ns h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl; exact trivial)
      | (with_reducible apply WindowInv.of_jp; assumption)
  · -- 3
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | exact h.congr rfl rfl rfl
      | exact h
      | (apply WindowInv.mod_sp h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl)
      | (apply WindowInv.feed_mod_ns h; intro _; exact ⟨rfl, rfl⟩; intro _; rfl; exact trivial)
      | (with_reducible apply WindowInv.of_jp; assumption)
  · -- other
    mon_pure_step
    exact h

def WinState (p : Nat) (b : Monitor) : Prop :=
  MInv b ∧ WindowInv p b ∧ Send82Quiet b

theorem feed_session (a : Monitor) (input : Input) :
    (Feed a input).session = step a.session input := by
  rw [feed_def]
  simp only [Id.run, pure]
  generalize step a.session input = s
  split
  · split
    · split
      · split
        · split
          · split <;> exact modifyAttempt_session _ _
          · exact modifyAttempt_session _ _
        · exact modifyAttempt_session _ _
      · split
        · split
          · split <;> rfl
          · rfl
        · rfl
    · split
      · split
        · split <;> rfl
        · rfl
      · rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

theorem WinState.feed_nsm {p : Nat} {b : Monitor} (hb : WinState p b) (raw : ByteArray) :
    WinState p (Feed b (.nsm raw)) := by
  refine ⟨hb.1.feed_harmless (input := .nsm raw) trivial,
    hb.2.1.feed_non_sent (.nsm raw) trivial, ?_⟩
  intro fr next hph hk
  rw [feed_session] at hph ⊢
  exact send82Quiet_step_nsm raw hb.2.2 fr next hph hk

theorem WinState.acceptBytes {p : Nat} {b : Monitor} (hb : WinState p b) (bs : ByteArray) :
    WinState p (Spec.Gate.acceptBytes b bs) := by
  have hses : (Spec.Gate.acceptBytes b bs).session = b.session := by
    unfold Spec.Gate.acceptBytes; simp only [Id.run, pure]; repeat' split
    all_goals first | rfl | exact modifyAttempt_session _ _
  refine ⟨hb.1.acceptBytes bs, hb.2.1.acceptBytes bs, ?_⟩
  intro fr next hph hk; rw [hses] at hph ⊢; exact hb.2.2 fr next hph hk

set_option maxHeartbeats 400000 in
theorem WindowInv.observe {p : Nat} {m : Model} {a : Monitor} {e : Edge}
    (hm : MInv a) (hw : WindowInv p a) (hsq : Send82Quiet a) :
    WindowInv p (Spec.Gate.observe m a e) := by
  unfold Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine forIn_change (P := WinState p) (Q := WindowInv p) _ _ _ _ ⟨hm, hw, hsq⟩ ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact ⟨hb.1.congr rfl rfl rfl, hb.2.1.congr rfl rfl rfl, hb.2.2⟩
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    change_jp1_step (WinState p)
    · intro r b hb
      refine forIn_change (P := WinState p) (Q := WindowInv p) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'; exact hb'.feed_nsm raw
      · intro b hb
        repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
        all_goals first
          | exact hb.2.1
          | exact hb.2.1.congr rfl rfl rfl
          | exact hb.2.1.fileStep _ _ _
          | exact hb.2.1.feed_non_sent _ trivial
          | (refine WindowInv.feed_non_sent ?_ _ trivial; exact hb.2.1.congr rfl rfl rfl)
          | (refine WindowInv.feed_non_sent ?_ _ trivial; exact (hb.2.1.feed_non_sent _ trivial).congr rfl rfl rfl)
          | (refine WindowInv.feed_sent ?_ ?_ ?_ _
             · exact hb.2.1.congr rfl rfl rfl
             · exact hb.1.congr rfl rfl rfl
             · exact hb.2.2)
          | (apply WindowInv.requestStep hb.2.1 <;> assumption; done)
          | (with_reducible apply WindowInv.of_jp; assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ ⟨hb.1.congr rfl rfl rfl, hb.2.1.congr rfl rfl rfl, hb.2.2⟩
      · exact hJ _ _ hb

theorem strictWindowInv_monAt (m : Model) (h : List Edge)
    (hsq : ∀ k < h.length, Send82Quiet (monAt m (h.take k))) :
    StrictWindowInv h.length (monAt m h) := by
  suffices ∀ (es pre : List Edge) (a : Monitor),
      a = monAt m pre →
      MInv a →
      StrictWindowInv pre.length a →
      (∀ k < es.length, Send82Quiet (monAt m (pre ++ es.take k))) →
      StrictWindowInv (pre ++ es).length
        (es.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) a) by
    simpa [monAt, monitor] using this h [] {} rfl empty_inv StrictWindowInv.empty
      (fun k hk => by simpa using hsq k hk)
  intro es
  induction es with
  | nil => intro pre a _ _ hsw _; simpa using hsw
  | cons e rest ih =>
    intro pre a ha hm hsw hsq'
    have hsq0 : Send82Quiet a := by rw [ha]; simpa using hsq' 0 (by simp)
    have hnext_w0 := (WindowInv.observe (m := m) (e := e) hm hsw.win hsq0).inc_pos
    have hnext_w : StrictWindowInv (pre ++ [e]).length {(observe m a e) with pos := a.pos + 1} := by
      have hpe : a.pos + 1 = (pre ++ [e]).length := by simp [hsw.win.pos_eq]
      rw [hpe]
      simpa [List.length_append] using hnext_w0
    have hnext_m : MInv {(observe m a e) with pos := a.pos + 1} :=
      (hm.observe (model := m) (e := e)).congr rfl rfl rfl
    have hnext_eq : {(observe m a e) with pos := a.pos + 1} = monAt m (pre ++ [e]) := by
      rw [ha]; simp [monAt, monitor, List.foldl_append]
    have hfin := ih (pre ++ [e]) _ hnext_eq hnext_m hnext_w (fun k hk => by
      have := hsq' (k + 1) (by simp; omega)
      simpa [List.append_assoc] using this)
    simpa [List.append_assoc] using hfin

theorem minv_monAt (m : Model) (h : List Edge) : MInv (monAt m h) := by
  suffices ∀ (es : List Edge) (a : Monitor), MInv a →
      MInv (es.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) a) by
    simpa [monAt, monitor] using this h {} empty_inv
  intro es
  induction es with
  | nil => intro a ha; exact ha
  | cons e rest ih =>
    intro a ha
    exact ih _ ((ha.observe (model := m) (e := e)).congr rfl rfl rfl)

end ProvableZdr.Gate.Proof.Launch
