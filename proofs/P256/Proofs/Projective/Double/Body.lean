import P256.Proofs.Projective.Double.Steps
import P256.Proofs.Projective.Double.CrossTerms.Correct
import P256.Proofs.Projective.Double.Products
import P256.Proofs.Projective.Double.Combinations
import P256.Proofs.Projective.Double.Output

set_option autoImplicit false

namespace P256.Proofs.Projective.Double

variable {inputRegister : X86.Syntax.Reg}

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Program.FieldCall P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem body_correct_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {origin : RamState} {atRow : Nat → BitVec 64 → Prop} (steps : BodySteps s origin boundary atRow) {start : Nat}
    (path : Advances boundary start origin t) (base : atRow start 0x105dc3)
    {point : Projective} (pre : CalleePre s boundary 0x105d80 0 96 1016 inputRegister)
    (state : FrameState s t 96 1016 728) (rip : t.RIP = 0x105dc3)
    (input : SquaresAt s t point) :
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (start+fuel) 0x106462 ∧ FrameState s u 96 1016 728 ∧
      u.RIP = 0x106462 ∧ OutputAt s u point := by
  obtain ⟨n₁, t₁, run₁, pStage0, frame₁, rip₁, values₁⟩ := cross_terms_correct_tracked steps path base pre state rip input
  have nextPath0 := (path.trans run₁)
  obtain ⟨n₂, t₂, run₂, pStage1, frame₂, rip₂, values₂⟩ := products_correct_tracked steps nextPath0 pStage0 pre frame₁ rip₁ values₁
  have nextPath1 := (nextPath0.trans run₂)
  obtain ⟨n₃, t₃, run₃, pStage2, frame₃, rip₃, values₃⟩ := combinations_correct_tracked steps nextPath1 pStage1 pre frame₂ rip₂ values₂
  have nextPath2 := (nextPath1.trans run₃)
  obtain ⟨n₄, t₄, run₄, pStage3, frame₄, rip₄, values₄⟩ := output_correct_tracked steps nextPath2 pStage2 pre frame₃ rip₃ values₃
  have nextPath3 := (nextPath2.trans run₄)
  exact ⟨n₁ + n₂ + n₃ + n₄, t₄, ((run₁.trans run₂).trans run₃).trans run₄, (by simpa only [Nat.add_assoc,Nat.reduceAdd] using pStage3),
    frame₄, rip₄, values₄⟩

theorem body_correct [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {point : Projective} (pre : CalleePre s boundary 0x105d80 0 96 1016 inputRegister)
    (state : FrameState s t 96 1016 728) (rip : t.RIP = 0x105dc3)
    (input : SquaresAt s t point) :
    ∃ fuel u, Advances boundary fuel t u ∧ FrameState s u 96 1016 728 ∧
      u.RIP = 0x106462 ∧ OutputAt s u point := by
  obtain ⟨n,u,run,_,rest⟩ := body_correct_tracked (BodySteps.untracked (origin := t))
    (show Advances boundary 0 t t from rfl) trivial pre state rip input
  exact ⟨n,u,run,rest⟩

end P256.Proofs.Projective.Double
