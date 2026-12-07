import P256.Proofs.Projective.Double.Steps
import P256.Proofs.Projective.Double.Combinations.Difference.Finish

set_option autoImplicit false


namespace P256.Proofs.Projective.Double

variable {inputRegister : X86.Syntax.Reg}

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Program.FieldCall P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Combinations
open CrossTerms (slot_add store_writes)

theorem Combinations.difference_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {origin : RamState} {atRow : Nat → BitVec 64 → Prop} (steps : BodySteps s origin boundary atRow) {start : Nat}
    (path : Advances boundary start origin t) (base : atRow start 0x1061ae)
    {point : Projective} (pre : CalleePre s boundary 0x105d80 0 96 1016 inputRegister)
    (state : FrameState s t 96 1016 728) (rip : t.RIP = 0x1061ae)
    (input : BProductAt s t point) :
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (start+fuel) 0x10623a ∧ FrameState s u 96 1016 728 ∧
      u.RIP = 0x10623a ∧ DifferenceAt s u point := by
  obtain ⟨_, u, run, pStage0, state, rip, input⟩ := difference_prepare_tracked steps path base pre state rip input
  have nextPath0 := (path.trans run)
  obtain ⟨_, v, run', pStage1, state', rip', input'⟩ := difference_finish_tracked steps nextPath0 pStage0 pre state rip input
  have nextPath1 := (nextPath0.trans run')
  exact ⟨_, v, run.trans run', (by simpa only [Nat.add_assoc,Nat.reduceAdd] using pStage1), state', rip', input'⟩

end P256.Proofs.Projective.Double
