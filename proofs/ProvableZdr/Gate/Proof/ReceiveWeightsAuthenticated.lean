import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate

local syntax "sessionDef%" ident : term
local macro_rules
  | `(sessionDef% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfoldSession " ident : tactic
local macro_rules
  | `(tactic| unfoldSession $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))))

private theorem drain_inactive (fuel : Nat) (s : Session)
    (inactive : (sessionDef% reading) s.phase = false) : (sessionDef% drain) fuel s = s := by
  cases fuel with
  | zero => rfl
  | succ k =>
    unfoldSession drain
    simp [inactive]

set_option maxHeartbeats 1000000

/-- Recover the actual authenticated frame body and plaintext from the
wire transition into writing, including a fragmented final read. -/
theorem weights_wire_authentication (s : Session) (bs kw : ByteArray) (keys : Keys) (j : Nat)
    (source : s.phase = .weights kw keys j)
    (target : (step s (.wire bs)).phase = .writing kw keys j) :
    let b := s.pending ++ bs
    let n := Hpke.fromBE (b.extract 4 8)
    b[3]! = 3 ∧ 8+n ≤ b.size ∧ ∃ plain, openChunk kw j (b.extract 8 (8+n)) = some plain := by
  rcases s with ⟨life,ph,buf,acts⟩
  change ph = _ at source
  subst ph
  let b := buf ++ bs
  let n := Hpke.fromBE (b.extract 4 8)
  change b[3]! = 3 ∧ 8+n ≤ b.size ∧ ∃ plain, openChunk kw j (b.extract 8 (8+n)) = some plain
  change ((sessionDef% drain) (b.size / 8 + 1) ⟨life,.weights kw keys j,b,acts⟩).phase = _ at target
  revert target
  unfoldSession drain
  intro target
  dsimp only [Id.run,pure,bind] at target
  split at target
  · contradiction
  · split at target
    · contradiction
    · split at target
      · contradiction
      · rename_i full
        by_cases tag : b[3]! = 3
        · refine ⟨tag,by dsimp [n]; omega,?_⟩
          cases opened : openChunk kw j (b.extract 8 (8+n)) with
          | some plain => exact ⟨plain,rfl⟩
          | none =>
            simp only [tag] at target
            revert target
            unfoldSession dispatch
            intro target
            simp only [opened,n] at target
            rw [drain_inactive _ _ (by rfl)] at target
            contradiction
        · revert target
          unfoldSession dispatch
          intro target
          split at target <;> try contradiction
          rw [drain_inactive _ _ (by rfl)] at target
          contradiction

end ProvableZdr.Gate.Proof.Receive
