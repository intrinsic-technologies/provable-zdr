import Crypto.Compat.Lift.Lockstep
import X86Proofs.Lift.Eval

namespace X86Proofs.Lift

@[cfg_eval] theorem RegMap.args53_entryMap (m n : Nat) [NeZero n] :
    (entryMap53 m).args53 n = RegMap.args53 [] n := by
  apply Vector.ext
  intro i hi
  rw [RegMap.getElem_args53 _ _ _ hi, RegMap.getElem_args53 _ _ _ hi]
  cases h : (entryMap53 m).lookup i with
  | none => rfl
  | some j =>
    obtain ⟨l₁, l₂, hρ, -⟩ := List.lookup_eq_some_iff.mp h
    obtain ⟨rfl, -⟩ := mem_entryMap53 (m := m) (i := i) (j := j)
      (by rw [hρ]; exact List.mem_append_right _ List.mem_cons_self)
    rfl

open Lean Meta in
/-- Evaluate an edge with the target generator and retain its first 53 argument indices. -/
dsimproc [cfg_eval] reduceRegMapArgs53 (RegMap.args53 _ _) := fun e => do
  let_expr RegMap.args53 ρ n inst ← e | return .continue
  let some full ← Eval.regMapArgs? (mkApp3 (mkConst ``RegMap.args) ρ n inst) | return .continue
  let some values ← CFG.Eval.vectorElements? full | return .continue
  let indices := values.extract 0 legacyRegCount
  return .done (← CFG.Eval.mkVectorLiteral (mkApp (mkConst ``Fin) n) (mkNatLit legacyRegCount) indices)

end X86Proofs.Lift
