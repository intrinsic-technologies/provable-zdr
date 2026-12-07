import ProvableZdr.Gate.Contracts.Launch.KillRetentionRequest

namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude
set_option quotPrecheck false
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

theorem HasKill.rows {i n a b} (h : HasKill i n a) (rows : b.attempts = a.attempts) :
    HasKill i n b := by simpa [HasKill,rows] using h

theorem HasKill.fileStep {i n a} (h : HasKill i n a) (e : Edge) (c : Call) (res : Int) :
    HasKill i n (FileStep a e c res) := by
  rw [fileStep_def]
  dsimp only [Id.run]
  repeat' split
  all_goals first | exact h | (apply HasKill.feed; exact h)

theorem HasKill.acceptBytes {i n a} (h : HasKill i n a) (bs : ByteArray) :
    HasKill i n (acceptBytes a bs) := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first | exact h | (apply HasKill.modify; exact h; exact fun _ kill => kill)

section
variable {i : Nat} {n : Int}

theorem kill_forIn {α : Type} (L : List α) (init : Monitor) (body : α → Monitor → Id (ForInStep Monitor))
    (h0 : HasKill i n init) (hb : ∀ x b, HasKill i n b → HasKill i n (ForInStep.value (body x b))) :
    HasKill i n (forIn L init body) := by
  induction L generalizing init with
  | nil => rw [List.forIn_nil]; exact h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hx := hb x init h0
    revert hx
    generalize body x init = r
    intro hx
    cases r with
    | done b => exact hx
    | yield b => exact ih b hx

theorem kill_bind_forIn {α : Type} (L : List α) (init : Monitor) (body : α → Monitor → Id (ForInStep Monitor))
    (k : Monitor → Id Monitor) (h0 : HasKill i n init)
    (hb : ∀ x b, HasKill i n b → HasKill i n (ForInStep.value (body x b)))
    (hk : ∀ b, HasKill i n b → HasKill i n (k b)) : HasKill i n (bind (forIn L init body) k) :=
  hk _ (kill_forIn L init body h0 hb)

theorem kill_have_jp0 {v : PUnit → Id Monitor} {body : (PUnit → Id Monitor) → Id Monitor}
    (hv : ∀ r, HasKill i n (v r)) (hb : ∀ J : PUnit → Id Monitor, (∀ r, HasKill i n (J r)) → HasKill i n (body J)) :
    HasKill i n (have J := v; body J) := hb v hv

theorem kill_have_jp1 {v : PUnit → Monitor → Id Monitor} {body : (PUnit → Monitor → Id Monitor) → Id Monitor}
    (hv : ∀ r b, HasKill i n b → HasKill i n (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, HasKill i n b → HasKill i n (J r b)) → HasKill i n (body J)) :
    HasKill i n (have J := v; body J) := hb v hv

theorem kill_have {β : Sort _} {v : β} {body : β → Id Monitor} (hb : HasKill i n (body v)) :
    HasKill i n (have x := v; body x) := hb

theorem kill_ite {c : Prop} [Decidable c] {t el : Id Monitor} (ht : c → HasKill i n t) (he : ¬c → HasKill i n el) :
    HasKill i n (if c then t else el) := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

theorem kill_pure {x : Monitor} (h : HasKill i n x) : HasKill i n (pure x : Id Monitor) := h

theorem HasKill.feed_of {b : Monitor} (h : HasKill i n b) (b' : Monitor) (att : b'.attempts = b.attempts)
    (input : Input) : HasKill i n (Feed b' input) :=
  (h.rows att).feed input
end

open Lean Meta Elab Tactic in
/-- `inv_have_step` for `HasKill`. -/
elab "kill_have_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``HasKill 3 then some tgt.appArg! else none)
    | throwError "kill_have_step: goal is not HasKill _"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "kill_have_step: not a have"
  let vty ← whnfR (← inferType v)
  let lemma ← match vty with
    | .forallE _ _ (.forallE _ _ _ _) _ => pure ``kill_have_jp1
    | .forallE _ _ _ _ => pure ``kill_have_jp0
    | _ => pure ``kill_have
  let ctx := [some (tgt.getArg! 0), some (tgt.getArg! 1)]
  let e ← if lemma == ``kill_have then mkAppOptM lemma (ctx ++ [none, some v, some body]).toArray
    else mkAppOptM lemma (ctx ++ [some v, some body]).toArray
  let gs ← g.apply e
  replaceMainGoal gs

open Lean Meta Elab Tactic in
elab "kill_ite_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``HasKill 3 then some tgt.appArg! else none)
    | throwError "kill_ite_step: goal is not HasKill _"
  unless arg.isAppOfArity ``ite 5 do throwError "kill_ite_step: not an if"
  let e ← mkAppOptM ``kill_ite #[some (tgt.getArg! 0), some (tgt.getArg! 1),
    some (arg.getArg! 1), some (arg.getArg! 2), some (arg.getArg! 3), some (arg.getArg! 4)]
  replaceMainGoal (← g.apply e)

open Lean Meta Elab Tactic in
elab "kill_pure_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some arg := (if tgt.isAppOfArity ``HasKill 3 then some tgt.appArg! else none)
    | throwError "kill_pure_step: goal is not HasKill _"
  unless arg.isAppOfArity ``Pure.pure 4 do throwError "kill_pure_step: not pure"
  let e ← mkAppOptM ``kill_pure #[some (tgt.getArg! 0), some (tgt.getArg! 1),
    some (arg.getArg! 3)]
  replaceMainGoal (← g.apply e)

set_option maxHeartbeats 4000000 in
/-- Observing the edge at position `p` keeps the invariant. -/
theorem HasKill.observe {model : Model} {i : Nat} {n : Int} {e : Edge} {a : Monitor}
    (h : HasKill i n a) : HasKill i n (observe model a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat kill_have_step
  refine kill_bind_forIn _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals try (exact hb)
    all_goals try (exact hb.rows rfl)
    all_goals try (exact hb.acceptBytes _)
  · intro b hb
    kill_have_step
    split
    kill_have_step
    · intro r b hb
      refine kill_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed (.nsm raw)
      · intro b hb
        repeat' (first
          | kill_have_step
          | kill_ite_step
          | kill_pure_step
          | (intro)
          | (split))
        all_goals first
          | (exact hb)
          | (exact hb.rows rfl)
          | (exact hb.feed _)
          | (refine HasKill.feed_of hb _ ?_ _ <;> rfl)
          | (refine HasKill.feed_of (hb.feed .fatal) _ ?_ _ <;> rfl)
          | (exact hb.fileStep _ _ _)
          | (apply HasKill.request hb <;> assumption)
          | (apply_assumption)
    · intro J hJ
      split
      · repeat kill_have_step
        exact hJ _ _ (hb.rows rfl)
      · exact hJ _ _ hb


theorem HasKill.suffix {m i n a} (h : HasKill i n a) (edges : List Edge) :
    HasKill i n (edges.foldl (fun a e => {(ProvableZdr.Spec.Gate.observe m a e) with pos := a.pos + 1}) a) := by
  induction edges generalizing a with
  | nil => exact h
  | cons e es ih => exact ih (h.observe (model := m) (e := e))

end ProvableZdr.Gate.Contracts.Attempt
