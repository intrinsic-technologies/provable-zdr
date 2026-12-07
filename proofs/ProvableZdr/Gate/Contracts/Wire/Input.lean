import ProvableZdr.Gate.Contracts.Wire.Header

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate

/-- The phases at which the release enters its session read loop. -/
inductive Receiving : Phase → Prop
  | attest : Receiving .attest
  | load (key) : Receiving (.load key)
  | weights (kw k j) : Receiving (.weights kw k j)
  | ready (k i) : Receiving (.ready k i)

/-- An actual reference input supplying fewer than eight cumulative bytes
retains the fragment and issues no action. -/
theorem partial_header {s : Session} (phase : Receiving s.phase) (more : ByteArray)
    (short : (s.pending ++ more).size < 8) :
    step s (.wire more) = {s with pending := s.pending ++ more} := by
  obtain ⟨life,ph,pending,actions⟩ := s
  cases phase <;>
    change (if decide ((pending ++ more).size < 8) then _ else _ : Id Session).run = _
  all_goals
    change (pending ++ more).size < 8 at short
    simp only [short, decide_true, ↓reduceIte] <;> rfl

/-- Bad magic rejects as soon as the full eight-byte header is present.
The reference session discards pending bytes and schedules cleanup. -/
theorem invalid_magic {s : Session} (phase : Receiving s.phase) (more : ByteArray)
    (header : 8 ≤ (s.pending ++ more).size)
    (invalid : (s.pending ++ more).extract 0 3 ≠ "ZG1".toUTF8) :
    (step s (.wire more)).phase = .truncating ∧ (step s (.wire more)).pending = .empty := by
  obtain ⟨life,ph,pending,actions⟩ := s
  change 8 ≤ (pending ++ more).size at header
  change (pending ++ more).extract 0 3 ≠ "ZG1".toUTF8 at invalid
  have bad : ((pending ++ more).extract 0 3 != "ZG1".toUTF8) = true := by
    simpa [-String.toUTF8_eq_toByteArray] using invalid
  cases phase <;> constructor
  all_goals
    first
    | change ((if decide ((pending ++ more).size < 8) then _ else
        if ((pending ++ more).extract 0 3 != "ZG1".toUTF8 || _) then _ else _ : Id Session).run).phase = _
    | change ((if decide ((pending ++ more).size < 8) then _ else
        if ((pending ++ more).extract 0 3 != "ZG1".toUTF8 || _) then _ else _ : Id Session).run).pending = _
  all_goals simp only [Nat.not_lt.mpr header, decide_false, Bool.false_eq_true, ↓reduceIte, bad,
    Bool.true_or, Id.run_pure] <;> rfl

/-- A failed release tag or length check triggers reference-session cleanup
as soon as eight bytes are present. -/
theorem invalid_length {s : Session} (phase : Receiving s.phase) (more : ByteArray)
    (header : 8 ≤ (s.pending ++ more).size)
    (reject : handlerAccepts (lengthHandler (s.pending ++ more)[3]!) s.phase
      (Hpke.fromBE ((s.pending ++ more).extract 4 8)) = false) :
    (step s (.wire more)).phase = .truncating ∧ (step s (.wire more)).pending = .empty := by
  rw [header_length] at reject
  obtain ⟨life,ph,pending,actions⟩ := s
  change 8 ≤ (pending ++ more).size at header
  change lengthOk ph (pending ++ more)[3]! (Hpke.fromBE ((pending ++ more).extract 4 8)) = false at reject
  have bad : (! lengthOk ph (pending ++ more)[3]! (Hpke.fromBE ((pending ++ more).extract 4 8))) = true := by
    rw [reject]; rfl
  cases phase <;> constructor
  all_goals
    first
    | change ((if decide ((pending ++ more).size < 8) then _ else
        if (_ || _) then _ else _ : Id Session).run).phase = _
    | change ((if decide ((pending ++ more).size < 8) then _ else
        if (_ || _) then _ else _ : Id Session).run).pending = _
  all_goals
    simp only [Nat.not_lt.mpr header, decide_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rename_i invalid
      exact False.elim (invalid (Bool.or_eq_true_iff.mpr (.inr bad)))

/-- Once a header passes the release's tag and length checks, an incomplete
body remains buffered. This includes the eight-byte header with no payload yet. -/
theorem partial_body {s : Session} (phase : Receiving s.phase) (more : ByteArray)
    (header : 8 ≤ (s.pending ++ more).size)
    (magic : (s.pending ++ more).extract 0 3 = "ZG1".toUTF8)
    (accepted : handlerAccepts (lengthHandler (s.pending ++ more)[3]!) s.phase
      (Hpke.fromBE ((s.pending ++ more).extract 4 8)) = true)
    (short : (s.pending ++ more).size < 8 + Hpke.fromBE ((s.pending ++ more).extract 4 8)) :
    step s (.wire more) = {s with pending := s.pending ++ more} := by
  rw [header_length] at accepted
  obtain ⟨life,ph,pending,actions⟩ := s
  change 8 ≤ (pending ++ more).size at header
  change (pending ++ more).size < 8 + Hpke.fromBE ((pending ++ more).extract 4 8) at short
  change (pending ++ more).extract 0 3 = "ZG1".toUTF8 at magic
  change lengthOk ph (pending ++ more)[3]! (Hpke.fromBE ((pending ++ more).extract 4 8)) = true at accepted
  have check : (((pending ++ more).extract 0 3 != "ZG1".toUTF8) ||
      !lengthOk ph (pending ++ more)[3]! (Hpke.fromBE ((pending ++ more).extract 4 8))) = false := by
    simp only [magic, bne_self_eq_false, accepted]; rfl
  cases phase <;>
    change (if decide ((pending ++ more).size < 8) then _ else
      if (_ || _) then _ else
      if (pending ++ more).size < 8 + Hpke.fromBE ((pending ++ more).extract 4 8) then _ else _
      : Id Session).run = _
  all_goals
    simp only [Nat.not_lt.mpr header, decide_false, Bool.false_eq_true, ↓reduceIte, short]
    split
    · rename_i bad
      exact False.elim (Bool.noConfusion (check.symm.trans bad))
    · rfl

end ProvableZdr.Gate.Contracts.Wire
