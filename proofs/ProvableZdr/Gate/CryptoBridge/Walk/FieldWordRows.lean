import ProvableZdr.Gate.CryptoBridge.Walk.FieldMemory

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open X86 X86.Machine X86.UserProcess X86Proofs
attribute [local instance] bodyBindings

theorem Block.keep {text} {tbl : BodyTable text} {sb ob ptrs last n ip next stop}
    (step : Row tbl sb ob ptrs ip next) (kept : Preserves tbl ip ptrs ptrs)
    (tail : Block tbl sb ob ptrs last n next stop) : Block tbl sb ob ptrs last (n+1) ip stop :=
  .cons step kept tail

scoped macro "field_ptrs" : tactic => `(tactic| (
  refine ⟨_,rfl,?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first | decide | exact fun _ => of_decide_eq_true rfl))

scoped macro "field_reg " next:term : tactic => `(tactic|
  apply Block.keep (next := $next) (by
    first
    | exact Row.reg (action := .keep) (by check_register_row) (fun _ h => h)
    | apply Row.reg (action := .write carry) _ (fun _ h => h)
      apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) rfl
      intro r
      exact ⟨_,rfl,by intro f h; change f = .CF at h; subst f; rfl⟩) (by field_ptrs))

scoped macro "field_cf " next:term " via " eff:term : tactic => `(tactic|
  apply Block.keep (next := $next) (by
    first
    | exact Row.cf (action := .keep) $eff (StackRow.register rfl rfl rfl) (fun _ h => h)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    | exact Row.cf (action := .write carry) $eff (StackRow.register rfl rfl rfl) (fun _ h => h)
        (fun _ _ => rfl) (fun _ _ => ⟨_,rfl,by intro f h; change f = .CF at h; subst f; rfl⟩)
        (fun _ _ => rfl)) (by field_ptrs))

scoped macro "field_load " x:term " from " base:term:max area:term:max "+" off:term : tactic => `(tactic|
  apply Block.keep (Row.load $x (base := $base) (a := $area) $off (by decide)
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (by decide) (fun _ => rfl)) (by field_ptrs))
scoped macro "field_arith " op:term:max x:term " from " base:term:max area:term:max "+" off:term : tactic => `(tactic|
  apply Block.keep (Row.arith $op $x (base := $base) (a := $area) $off (by decide)
    (ArithmeticLoad.register rfl rfl rfl rfl) (by decide) (fun _ => rfl)) (by field_ptrs))
scoped macro "field_store " x:term " to " base:term:max area:term:max "+" off:term : tactic => `(tactic|
  apply Block.keep (Row.store $x (base := $base) (a := $area) $off (by decide)
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl (by decide) (by decide)
    (fun _ => rfl)) (by field_ptrs))

end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
