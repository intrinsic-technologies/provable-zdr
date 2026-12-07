import P256.Proofs.Projective.Double.Steps
import P256.Proofs.Projective.Double.Combinations.BProduct
import P256.Proofs.Projective.Double.Combinations.Difference
import P256.Proofs.Projective.Double.Combinations.Triple
import P256.Proofs.Projective.Double.Combinations.Finish

set_option autoImplicit false

namespace P256.Proofs.Projective.Double

variable {inputRegister : X86.Syntax.Reg}

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Program.FieldCall P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem combinations_correct_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {origin : RamState} {atRow : Nat → BitVec 64 → Prop} (steps : BodySteps s origin boundary atRow) {start : Nat}
    (path : Advances boundary start origin t) (base : atRow start 0x1060fe)
    {point : Projective} (pre : CalleePre s boundary 0x105d80 0 96 1016 inputRegister)
    (state : FrameState s t 96 1016 728) (rip : t.RIP = 0x1060fe)
    (input : ProductsAt s t point) :
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (start+fuel) 0x10635a ∧ FrameState s u 96 1016 728 ∧
      u.RIP = 0x10635a ∧ CombinationsAt s u point := by
  obtain ⟨_, u, run₁, pStage0, state₁, rip₁, values₁⟩ := Combinations.b_product_tracked steps path base pre state rip input
  have nextPath0 := (path.trans run₁)
  obtain ⟨_, v, run₂, pStage1, state₂, rip₂, values₂⟩ := Combinations.difference_tracked steps nextPath0 pStage0 pre state₁ rip₁ values₁
  have nextPath1 := (nextPath0.trans run₂)
  obtain ⟨_, w, run₃, pStage2, state₃, rip₃, values₃⟩ := Combinations.triple_tracked steps nextPath1 pStage1 pre state₂ rip₂ values₂
  have nextPath2 := (nextPath1.trans run₃)
  obtain ⟨_, z, run₄, pStage3, state₄, rip₄, values₄⟩ := Combinations.finish_tracked steps nextPath2 pStage2 pre state₃ rip₃ values₃
  have nextPath3 := (nextPath2.trans run₄)
  exact ⟨_, z, ((run₁.trans run₂).trans run₃).trans run₄, (by simpa only [Nat.add_assoc,Nat.reduceAdd] using pStage3), state₄, rip₄, values₄⟩

end P256.Proofs.Projective.Double
