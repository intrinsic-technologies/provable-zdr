import Lean
import ProvableZdr.Spec.Gate.Session

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate

-- The frozen session module predates Lean's module system. Resolve its
-- private parser definitions only in the proof simplifier.
local macro "sessionAdvance" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.advance)
local macro "sessionDrain" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.drain)
local macro "unfoldAdvance" : tactic => do
  let adv := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.advance)
  `(tactic| unfold $adv:ident)
local macro "unfoldDrain" : tactic => do
  let drain := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.drain)
  `(tactic| unfold $drain:ident)

private theorem drain_short (s : Session) (short : s.pending.size < 8) :
    sessionDrain (s.pending.size / 8 + 1) s = s := by
  rw [Nat.div_eq_of_lt short]
  unfoldDrain
  simp [short]

set_option maxRecDepth 8192 in
/-- With fewer than eight pending bytes the parser cannot consume a new
frame on a full send. The continuation is therefore the successor phase. -/
theorem full_send_phase {s : Session} {f next} (sending : s.phase = .sending f next)
    (short : s.pending.size < 8) (running : next ≠ .paused) :
    (step s (.sent true)).phase = next := by
  have adv : (sessionAdvance s (.sent true)).pending = s.pending ∧
      (sessionAdvance s (.sent true)).phase = next := by
    unfoldAdvance
    rw [sending]
    by_cases rep : (f.kind == 0x82) = true
    all_goals cases next <;> first | contradiction | (simp only [rep, ite_true, ite_false] <;> constructor <;> first | rfl | trivial)
  unfold step
  rw [drain_short _ (adv.1 ▸ short)]
  exact adv.2

/-- A short write, or a completed terminal frame, moves the session to
truncation. In both cases the parser's pending input is empty. -/
theorem terminal_send_phase {s : Session} {f next} (complete : Bool)
    (sending : s.phase = .sending f next) (terminal : complete = false ∨ next = .paused) :
    (step s (.sent complete)).phase = .truncating := by
  have adv : (sessionAdvance s (.sent complete)).pending = .empty ∧
      (sessionAdvance s (.sent complete)).phase = .truncating := by
    unfoldAdvance
    rw [sending]
    cases complete with
    | false => exact ⟨rfl,rfl⟩
    | true =>
      rcases terminal with bad | rfl
      · contradiction
      · exact ⟨rfl,rfl⟩
  unfold step
  rw [drain_short _ (by rw [adv.1]; decide)]
  exact adv.2

/-- The send continuation retains a short parser buffer. A short write or
the terminal continuation clears it before the parser resumes. -/
theorem send_pending_short {s : Session} {f next} (done : Bool)
    (sending : s.phase = .sending f next) (short : s.pending.size < 8) :
    (step s (.sent done)).pending.size < 8 := by
  have less : (sessionAdvance s (.sent done)).pending.size < 8 := by
    unfoldAdvance
    rw [sending]
    cases done with
    | false => exact (by decide : 0 < 8)
    | true =>
      by_cases rep : (f.kind == 0x82) = true
      all_goals cases next <;> simp only [rep,ite_true,ite_false] <;> first | exact short | exact (by decide : 0 < 8)
  unfold step
  rw [drain_short _ less]
  exact less

end ProvableZdr.Gate.Contracts.Wire
