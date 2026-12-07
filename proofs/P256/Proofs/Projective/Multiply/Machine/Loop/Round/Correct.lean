import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Prepare
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Lookup
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Add
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Finish

set_option autoImplicit false

namespace P256.Proofs.Projective.Multiply.Machine.Loop.Round

open P256.Spec P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem round_correct_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective} {n : Nat} {origin : RamState} {atRow : Nat → BitVec 64 → Prop}
    (steps : RoundSteps s origin boundary atRow) {start : Nat} (path : Advances boundary start origin t)
    (base : atRow start 0x103340) (pre : Pre s boundary)
    (input : Lookup.TableAt s (s.regValue .rsi) table)
    (state : LoopState s t table n) (bound : n < 64) :
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (start+fuel) (if n+1 < 64 then 0x103340 else 0x103425) ∧ LoopState s u table (n+1) := by
  obtain ⟨a,v,runV,pV,stateV,ax⟩ := prepare_round_tracked steps path base pre state bound
  obtain ⟨b,w,runW,pW,stateW⟩ := prepare_copy_tracked steps (path.trans runV) pV pre stateV ax
  have toW := (path.trans runV).trans runW
  obtain ⟨c,x,runX,pX,stateX,selected⟩ := lookup_round_tracked steps toW pW pre input stateW
  obtain ⟨d,y,runY,pY,stateY,axY⟩ := add_round_tracked steps (toW.trans runX) pX pre stateX selected
  obtain ⟨e,u,runU,pU,stateU⟩ := finish_round_tracked steps ((toW.trans runX).trans runY) pY pre stateY axY
  exact ⟨a+b+c+d+e,u,(((runV.trans runW).trans runX).trans runY).trans runU,
    by simpa only [Nat.add_assoc] using pU,stateU⟩

theorem round_correct [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective} {n : Nat} (pre : Pre s boundary)
    (input : Lookup.TableAt s (s.regValue .rsi) table)
    (state : LoopState s t table n) (bound : n < 64) :
    ∃ fuel u, Advances boundary fuel t u ∧ LoopState s u table (n+1) := by
  obtain ⟨fuel,u,run,_,st⟩ := round_correct_tracked (RoundSteps.untracked pre)
    (show Advances boundary 0 t t from rfl) trivial pre input state bound
  exact ⟨fuel,u,run,st⟩

end P256.Proofs.Projective.Multiply.Machine.Loop.Round
