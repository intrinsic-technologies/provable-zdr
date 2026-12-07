import ProvableZdr.Gate.Contracts.Reply.SessionStep

/-! Where a LOAD key can come from: a session holding a LOAD key after a
step already held it, or was in the NSM phase for that key. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (pause_def)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- The cut condition for LOAD key `sk`. -/
def KeyAt (s : Session) (sk : ByteArray) : Prop := keyOf s.phase = some sk ∨ base s.phase = .nsm sk

theorem dispatch_keyOf {t : Session} {f : Frame} {sk} (rd : Reading t.phase = true)
    (h : keyOf (Dispatch t f).phase = some sk) :
    t.phase = .load sk := by
  cases hp : t.phase with
  | attest => rw [dispatch_attest hp] at h; split at h <;> simp [keyOf] at h
  | load sk' =>
    rw [dispatch_load hp] at h
    split at h
    · split at h <;> simp [keyOf] at h
    · simp [keyOf] at h; rw [h]
  | weights => rw [dispatch_weights hp] at h; split at h <;> (try split at h) <;> simp [keyOf] at h
  | ready => rw [dispatch_ready hp] at h; split at h <;> (try split at h) <;> (try split at h) <;> simp [keyOf] at h
  | _ => rw [hp] at rd; simp [ProvableZdr.Gate.Contracts.Attempt.reading_def] at rd

theorem dispatch_base {t : Session} {f : Frame} {sk} (rd : Reading t.phase = true)
    (h : base (Dispatch t f).phase = .nsm sk) : False := by
  cases hp : t.phase with
  | attest => rw [dispatch_attest hp] at h; split at h <;> simp [base] at h
  | load => rw [dispatch_load hp] at h; split at h <;> (try split at h) <;> simp [base] at h
  | weights => rw [dispatch_weights hp] at h; split at h <;> (try split at h) <;> simp [base] at h
  | ready => rw [dispatch_ready hp] at h; split at h <;> (try split at h) <;> (try split at h) <;> simp [base] at h
  | _ => rw [hp] at rd; simp [ProvableZdr.Gate.Contracts.Attempt.reading_def] at rd

/-- One step whose result holds a LOAD key: the session held it, or was in its NSM phase. -/
theorem key_step {s : Session} {input : Input} {sk} (h : keyOf (step s input).phase = some sk) :
    KeyAt s sk := by
  unfold step at h
  generalize ha : Adv s input = a at h
  obtain ⟨_, loadKey, keyed, _⟩ := ha ▸ advance_ok s input
  obtain ⟨fs, t, c, res⟩ := drain_consumes (a.pending.size / 8 + 1) a
  rcases res with res | res
  · rw [res] at h
    rcases c.short with ⟨_, rfl⟩ | ⟨f, rest, head, _, rfl⟩
    · exact keyed sk h
    · exact .inl (loadKey sk (dispatch_keyOf (t := {a with pending := rest}) head.reading h))
  · rw [res, pause_def] at h; simp [keyOf] at h

/-- An NSM input never yields an NSM phase the session did not already hold. -/
theorem base_step_nsm {s : Session} {raw : ByteArray} {sk}
    (h : base (step s (.nsm raw)).phase = .nsm sk) : base s.phase = .nsm sk := by
  unfold step at h
  generalize ha : Adv s (.nsm raw) = a at h
  obtain ⟨_, _, _, based⟩ := ha ▸ advance_ok s (.nsm raw)
  obtain ⟨fs, t, c, res⟩ := drain_consumes (a.pending.size / 8 + 1) a
  rcases res with res | res
  · rw [res] at h
    rcases c.short with ⟨_, rfl⟩ | ⟨f, rest, head, _, rfl⟩
    · rcases based sk h with done | ⟨bs, bad⟩
      · exact done
      · cases bad
    · exact (dispatch_base (t := {a with pending := rest}) head.reading h).elim
  · rw [res, pause_def] at h; simp [base] at h

theorem keyAt_step_nsm {s : Session} {raw sk} (h : KeyAt (step s (.nsm raw)) sk) : KeyAt s sk := by
  rcases h with k | b
  · exact key_step k
  · exact .inr (base_step_nsm b)

end ProvableZdr.Gate.Contracts.Reply
