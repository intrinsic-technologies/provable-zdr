import Lean
import ProvableZdr.Gate.Contracts.Reply.RecordsCons
import ProvableZdr.Spec.Gate.Session

/-! The session's `drain` dispatches a sequence of complete records from the
head of its pending buffer. On the stream, these are exactly the leading
records parsed by the statement's `records`. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate

local syntax "sessionDef%" ident : term
local macro_rules
  | `(sessionDef% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfoldSession " ident : tactic
local macro_rules
  | `(tactic| unfoldSession $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))))

/-- The record at the head of the pending buffer, its length field, and the bytes after it. -/
structure HeadRecord (s : Session) (f : Frame) (rest : ByteArray) : Prop where
  reading : (sessionDef% reading) s.phase = true
  long : 8 ≤ s.pending.size
  magic : s.pending.extract 0 3 = "ZG1".toUTF8
  length : lengthOk s.phase s.pending[3]! (Hpke.fromBE (s.pending.extract 4 8)) = true
  full : 8 + Hpke.fromBE (s.pending.extract 4 8) ≤ s.pending.size
  frame : f = ⟨s.pending[3]!, s.pending.extract 8 (8 + Hpke.fromBE (s.pending.extract 4 8))⟩
  rest : rest = s.pending.extract (8 + Hpke.fromBE (s.pending.extract 4 8)) s.pending.size

theorem HeadRecord.size {s f rest} (r : HeadRecord s f rest) :
    f.body.size = Hpke.fromBE (s.pending.extract 4 8) := by
  rw [r.frame, ByteArray.size_extract]
  have := r.full
  omega

theorem HeadRecord.kind {s f rest} (r : HeadRecord s f rest) : f.kind = s.pending[3]! := by
  rw [r.frame]

theorem HeadRecord.lengthOk {s f rest} (r : HeadRecord s f rest) :
    lengthOk s.phase f.kind f.body.size = true := by
  rw [r.kind, r.size]; exact r.length

theorem HeadRecord.records {s f rest} (r : HeadRecord s f rest) (more : ByteArray) :
    records (s.pending ++ more) = f :: records (rest ++ more) := by
  rw [records_cons s.pending more r.long r.magic r.full, ← r.frame, ← r.rest]

/-- The dispatched records, in order, from a session to the one where draining stopped. -/
inductive Consumes : Session → List Frame → Session → Prop where
  | done {s} : Consumes s [] s
  | next {s f rest fs t} : HeadRecord s f rest →
      Consumes ((sessionDef% dispatch) {s with pending := rest} f) fs t → Consumes s (f :: fs) t

/-- A dispatch keeps the remaining bytes, except when it ends the session. -/
theorem dispatch_pending (s : Session) (f : Frame) :
    ((sessionDef% dispatch) s f).pending = s.pending ∨ ((sessionDef% dispatch) s f).phase = .truncating := by
  rcases s with ⟨life,phase,pending,actions⟩
  rcases f with ⟨tag,body⟩
  unfoldSession dispatch
  split
  all_goals first
    | (left; rfl)
    | (simp only [] ; split <;> first | (left; rfl) | (right; rfl) | skip)
    | skip

/-- Draining stops at a session reached by dispatching complete leading
records, or ends the session there on a malformed header. -/
theorem drain_consumes (fuel : Nat) (s : Session) :
    ∃ fs t, Consumes s fs t ∧
      ((sessionDef% drain) fuel s = t ∨ (sessionDef% drain) fuel s = (sessionDef% pause) t) := by
  induction fuel generalizing s with
  | zero => exact ⟨[], s, .done, .inl rfl⟩
  | succ fuel ih =>
    unfoldSession drain
    simp only [Id.run]
    split
    · exact ⟨[], s, .done, .inl rfl⟩
    · rename_i open_
      split
      · exact ⟨[], s, .done, .inr rfl⟩
      · rename_i good
        split
        · exact ⟨[], s, .done, .inl rfl⟩
        · rename_i full
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at open_ good
          have head : HeadRecord s _ _ := {
            reading := open_.1
            long := Nat.le_of_not_lt open_.2
            magic := by simpa using good.1
            length := good.2
            full := Nat.le_of_not_lt full
            frame := rfl
            rest := rfl }
          obtain ⟨fs, t, c, result⟩ := ih ((sessionDef% dispatch) _ _)
          exact ⟨_ :: fs, t, .next head c, result⟩

end ProvableZdr.Gate.Contracts.Reply
