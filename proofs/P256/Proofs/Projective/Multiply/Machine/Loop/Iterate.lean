import P256.Proofs.Projective.Multiply.Machine.Loop.Round.State

set_option autoImplicit false

namespace P256.Proofs.Projective.Multiply.Machine.Loop

open P256.Spec P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem iterate_rounds [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective}
    (step : ∀ {u : RamState} {n : Nat}, Round.LoopState s u table n → n < 64 →
      ∃ fuel v, Advances boundary fuel u v ∧ Round.LoopState s v table (n+1))
    (initial : Round.LoopState s t table 0) {n : Nat} (bound : n ≤ 64) :
    ∃ fuel u, Advances boundary fuel t u ∧ Round.LoopState s u table n := by
  induction n with
  | zero => exact ⟨0, t, rfl, initial⟩
  | succ n ih =>
    obtain ⟨a, u, runU, stateU⟩ := ih (by omega)
    obtain ⟨b, v, runV, stateV⟩ := step stateU (by omega)
    exact ⟨a+b, v, runU.trans runV, stateV⟩

/-- Carry the paired instruction cursor across the 64 digit rounds. -/
theorem iterate_rounds_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective} {atRow : Nat → BitVec 64 → Prop} {start : Nat}
    (path : Advances boundary start s t)
    (step : ∀ {j u n}, Advances boundary j s u → atRow j 0x103340 → Round.LoopState s u table n → n < 64 →
      ∃ fuel v, Advances boundary fuel u v ∧ atRow (j+fuel) (if n+1 < 64 then 0x103340 else 0x103425) ∧
        Round.LoopState s v table (n+1))
    (base : atRow start 0x103340) (initial : Round.LoopState s t table 0) {n : Nat} (bound : n ≤ 64) :
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (start+fuel) (if n < 64 then 0x103340 else 0x103425) ∧
      Round.LoopState s u table n := by
  induction n with
  | zero => exact ⟨0,t,rfl,base,initial⟩
  | succ n ih =>
    have past : n < 64 := by omega
    obtain ⟨a,u,runU,pU,stateU⟩ := ih (by omega)
    obtain ⟨b,v,runV,pV,stateV⟩ := step (path.trans runU) (by simpa only [if_pos past] using pU) stateU past
    exact ⟨a+b,v,runU.trans runV,by simpa only [Nat.add_assoc] using pV,stateV⟩

end P256.Proofs.Projective.Multiply.Machine.Loop
