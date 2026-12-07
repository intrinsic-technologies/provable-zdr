import ProvableZdr.Llama2c.BuildTokenizer.Machine.FwritexRegion

/-! Sliced certification helpers for large functions (e.g. `printf_core`, 572
blocks / 2,166 instructions) so each module stays small and well within memory
and heartbeat limits. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagCheck

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace
open Mallocng.ScratchDepth.Interior Lean Elab Tactic Command

private def buildLocalTree (lemmas : Array Ident) : Nat → Nat → Nat → CommandElabM (TSyntax `term)
  | 0, _, _ => `(expiryLocal_table_nil _)
  | fuel + 1, i, stride => do
    let some leaf := lemmas[i]? | return ← `(expiryLocal_table_nil _)
    let left ← buildLocalTree lemmas fuel (i + stride) (stride * 2)
    let right ← buildLocalTree lemmas fuel (i + 2 * stride) (stride * 2)
    `(expiryLocal_table_node _ _ _ _ ($leaf _) $left $right)

private def buildGuardedTree (lemmas : Array Ident) : Nat → Nat → Nat → CommandElabM (TSyntax `term)
  | 0, _, _ => `(guarded_table_nil)
  | fuel + 1, i, stride => do
    let some leaf := lemmas[i]? | return ← `(guarded_table_nil)
    let left ← buildGuardedTree lemmas fuel (i + stride) (stride * 2)
    let right ← buildGuardedTree lemmas fuel (i + 2 * stride) (stride * 2)
    `(guarded_table_node _ _ _ ($leaf _) $left $right)

/-- Certify `ExpiryLocal` and `Guarded` for blocks `[start, stop)` of `fn`,
    exporting `<fn>.loc_b<i>` and `<fn>.grd_b<i>` for later assembly. -/
elab "diag_certify_range " fn:ident start:num stop:num : command => do
  let sym := fn.getId
  for i in [start.getNat : stop.getNat] do
    let block := Name.mkSimple ("b" ++ toString i)
    let body := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ block)
    let locLeaf := mkIdent (sym ++ Name.mkSimple ("loc_b" ++ toString i))
    let grdLeaf := mkIdent (sym ++ Name.mkSimple ("grd_b" ++ toString i))
    elabCommand (← `(command| theorem $locLeaf (p : Placement) :
        ExpiryLocal code ($body p) := by diag_local_body $body))
    elabCommand (← `(command| theorem $grdLeaf (p : Placement) :
        Guarded ($body p) := by diag_guarded_body $body))

/-- Assemble `<fn>.localBlocks` and `<fn>.guardedBlocks` from already-proved
    `<fn>.loc_b0 .. <fn>.loc_b(size-1)` and `<fn>.grd_b0 .. <fn>.grd_b(size-1)`. -/
elab "diag_assemble_fn " fn:ident size:num : command => do
  let sym := fn.getId
  let ir := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ `ir)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ sym.toString))
  let mut locLemmas := #[]
  let mut grdLemmas := #[]
  for i in [:size.getNat] do
    locLemmas := locLemmas.push (mkIdent (sym ++ Name.mkSimple ("loc_b" ++ toString i)))
    grdLemmas := grdLemmas.push (mkIdent (sym ++ Name.mkSimple ("grd_b" ++ toString i)))
  let lTree ← buildLocalTree locLemmas locLemmas.size 0 1
  let gTree ← buildGuardedTree grdLemmas grdLemmas.size 0 1
  let locName := mkIdent (sym ++ `localBlocks)
  let grdName := mkIdent (sym ++ `guardedBlocks)
  elabCommand (← `(command| theorem $locName : ∀ b body, ($ir $place).blocks b = some body →
      ExpiryLocal code body := $lTree))
  elabCommand (← `(command| theorem $grdName : ∀ b body, ($ir $place).blocks b = some body →
      Guarded body := $gTree))

/-- Static decoder check for instruction `i` of `fn` at `place`. -/
abbrev DecodeOK (fn : LiftedFn KernelData) (place : Placement) (i : Nat) : Prop :=
  let p := place.pc fn.code i
  0x401000 ≤ p.toNat ∧ p.toNat + shutdownWidth p ≤ 0x401000 + 69718 ∧
  shutdownDecode p = true ∧ outsideSites p = true

/-- Combine adjacent decoded instruction ranges `[base, base+n)` and `[base+n, base+n+m)`. -/
theorem decodeRange_append {fn : LiftedFn KernelData} {place : Placement} {base n m : Nat}
    (left : ∀ i : Fin n, DecodeOK fn place (base + i.val))
    (right : ∀ i : Fin m, DecodeOK fn place (base + n + i.val)) :
    ∀ i : Fin (n + m), DecodeOK fn place (base + i.val) := by
  intro i
  by_cases h : i.val < n
  · exact left ⟨i.val, h⟩
  · have := right ⟨i.val - n, by omega⟩
    have eq : base + n + (i.val - n) = base + i.val := by omega
    rwa [eq] at this

private theorem jump_mono {c1 c2 : Sym → Nat} (le : ∀ g, c1 g ≤ c2 g) {f : Sym} {n : Nat}
    {e : Edge Target Target.sig n}
    (h : Targets.targets c1 f (.terminate (.br e)) = true) :
    Targets.targets c2 f (.terminate (.br e)) = true := by
  rcases e with ⟨target, args⟩
  cases target with
  | «local» b => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) (le f))
  | fn g => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) (le g))
  | dyn | sys | trap | sigreturn => cases h

private theorem call_mono {c1 c2 : Sym → Nat} (le : ∀ g, c1 g ≤ c2 g) {f : Sym} {n : Nat}
    {e : Edge Target Target.sig n} {k : Cont Target Target.sig Reg.count n}
    (h : Targets.targets c1 f (.terminate (.call e k)) = true) :
    Targets.targets c2 f (.terminate (.call e k)) = true := by
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · rcases e with ⟨target, args⟩
    cases target with
    | sys | trap => rfl
    | «local» b => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hl) (le f))
    | fn g => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hl) (le g))
    | dyn | sigreturn => cases hl
  · obtain @⟨_, target, kept, arity, guard⟩ := k
    cases target with
    | «local» b => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hr) (le f))
    | fn g => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hr) (le g))
    | dyn | sys | trap | sigreturn => cases hr

/-- Target-closure certificates are monotone in the region's function block-count map. -/
theorem targets_mono {c1 c2 : Sym → Nat} (le : ∀ g, c1 g ≤ c2 g) {f : Sym} {n : Nat}
    {body : Body KernelData n} (h : Targets.targets c1 f body = true) :
    Targets.targets c2 f body = true := by
  induction body with
  | letOp _ _ next ih => exact ih h
  | terminate term =>
    cases term with
    | br e => exact jump_mono le h
    | condBr _ l r =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨jump_mono le (e := l) hl, jump_mono le (e := r) hr⟩
    | switchBr _ es =>
      simp only [Targets.targets, List.all_eq_true] at h ⊢
      intro e he
      exact jump_mono le (e := e.2) (h e he)
    | switchCall _ es k =>
      obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · simp only [List.all_eq_true] at hs ⊢
        intro e he
        have step := call_mono le (e := e.2) (k := k) (Bool.and_eq_true_iff.mpr ⟨hs e he, hk⟩)
        exact (Bool.and_eq_true_iff.mp step).1
      · obtain @⟨_, target, kept, arity, guard⟩ := k
        cases target with
        | «local» b => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hk) (le f))
        | fn g => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hk) (le g))
        | dyn | sys | trap | sigreturn => cases hk
    | call e k => exact call_mono le h
    | ret _ _ => rfl

/-- Lift any `CheckedFunction` from a sub-region `R` to a larger region count `c2`. -/
theorem checkedFunctionOfRegionMono {R : NativeRegion} {c2 : Sym → Nat} {f : Sym}
    (le : ∀ g, R.count g ≤ c2 g) (member : 0 < R.count f) :
    CheckedFunction c2 f :=
  ⟨fun found blk =>
    let ⟨pos, tg, loc, grd⟩ := R.blocks member found blk
    ⟨pos, targets_mono le tg, loc, grd⟩,
   fun found blk => R.pc member found blk⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagCheck
