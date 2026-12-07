import ProvableZdr.Gate.Contracts.Reply.SessionKey

/-! The early phases (ATTEST, drawing, NSM): a session leaves them only on an
NSM reply that is a document, into sending that document before LOAD with
the NSM phase's key; once left, it never returns, and an ended session stays ended. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "Pause" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause

def Early (p : Phase) : Prop := cls p = .attest ∨ cls p = .attested

variable {s : Session} {input : Input}

theorem adv_sending_cases {f p} (h : s.phase = .sending f p) :
    (Adv s input).phase = s.phase ∨ (Adv s input).phase = p ∨ (Adv s input).phase = .truncating := by
  rw [advance_def, h]
  cases input <;> simp only [pause_def, emit_def, sendFrame_def, h]
  all_goals (repeat' split)
  all_goals (try (injections; subst_vars))
  all_goals simp_all

theorem adv_drawing_cases {ch n} (h : s.phase = .drawing ch n) :
    (∃ ch' n', (Adv s input).phase = .drawing ch' n') ∨ (∃ sk, (Adv s input).phase = .nsm sk) ∨
      (Adv s input).phase = .truncating := by
  rw [advance_def, h]
  cases input <;> simp only [pause_def, emit_def, sendFrame_def, h]
  all_goals (repeat' split)
  all_goals (try (injections; subst_vars))
  all_goals simp_all

theorem adv_nsm_cases {sk} (h : s.phase = .nsm sk) :
    (Adv s input).phase = .nsm sk ∨ (Adv s input).phase = .truncating ∨
      ∃ raw doc, input = .nsm raw ∧ document raw = some doc ∧
        (Adv s input).phase = .sending ⟨0x81, doc⟩ (.load sk) := by
  rw [advance_def, h]
  cases input <;> simp only [pause_def, emit_def, sendFrame_def, h]
  all_goals (repeat' split)
  all_goals (try (injections; subst_vars))
  all_goals simp_all

/-- One advance from an attested-class phase. -/
theorem adv_attested : ∀ (p : Phase), ∀ (s : Session), s.phase = p → cls p = .attested →
    (cls (Adv s input).phase = .attested ∧ base (Adv s input).phase = base p) ∨
    cls (Adv s input).phase = .done ∨
    (∃ ch n ch' n', base p = .drawing ch n ∧ base (Adv s input).phase = .drawing ch' n') ∨
    (∃ ch n sk, base p = .drawing ch n ∧ (Adv s input).phase = .nsm sk) ∨
    ∃ sk raw doc, p = .nsm sk ∧ input = .nsm raw ∧ document raw = some doc ∧
      (Adv s input).phase = .sending ⟨0x81, doc⟩ (.load sk) := by
  intro p
  induction p with
  | drawing ch n =>
    intro s h _
    rcases adv_drawing_cases (input := input) h with ⟨ch', n', e⟩ | ⟨sk, e⟩ | e
    · exact .inr (.inr (.inl ⟨ch, n, ch', n', rfl, by rw [e]; rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨ch, n, sk, rfl, e⟩)))
    · exact .inr (.inl (by rw [e]; rfl))
  | nsm sk =>
    intro s h _
    rcases adv_nsm_cases (input := input) h with e | e | ⟨raw, doc, hi, hd, e⟩
    · exact .inl ⟨by rw [e]; rfl, by rw [e]⟩
    · exact .inr (.inl (by rw [e]; rfl))
    · exact .inr (.inr (.inr (.inr ⟨sk, raw, doc, rfl, hi, hd, e⟩)))
  | sending f p ih =>
    intro s h c
    rcases adv_sending_cases (input := input) h with e | e | e
    · exact .inl ⟨by rw [e, h]; exact c, by rw [e, h]⟩
    · exact .inl ⟨by rw [e]; exact c, by rw [e]; rfl⟩
    · exact .inr (.inl (by rw [e]; rfl))
  | _ => intro s _ c; cases c

theorem reading_early {p : Phase} (rd : Reading p = true) (early : Early p) : p = .attest := by
  cases p <;> simp_all [reading_def, Early, cls]

theorem not_reading_attested {p : Phase} (c : cls p = .attested) : Reading p = false := by
  cases p <;> simp_all [reading_def, cls]

theorem not_reading_done {p : Phase} (c : cls p = .done) : Reading p = false := by
  cases r : Reading p
  · rfl
  · exact absurd c (reading_cls r)

/-- The dispatch outcomes from each reading phase, by class. -/
theorem dispatch_cls {t : Session} (rd : Reading t.phase = true) (f : Frame) :
    (t.phase = .attest ∧ Early (Dispatch t f).phase ∧ keyOf (Dispatch t f).phase = none ∧
      ∀ sk, base (Dispatch t f).phase ≠ .nsm sk) ∨
    (¬ Early t.phase ∧ ¬ Early (Dispatch t f).phase) := by
  cases hp : t.phase with
  | attest =>
    left
    rw [dispatch_attest hp]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> split <;> simp [Early, cls, keyOf, base]
  | load sk =>
    right; rw [dispatch_load hp]
    refine ⟨by simp [Early, cls], ?_⟩
    split
    · split <;> simp [Early, cls]
    · simp [Early, cls]
  | weights =>
    right; rw [dispatch_weights hp]
    refine ⟨by simp [Early, cls], ?_⟩
    split
    · split <;> simp [Early, cls]
    · simp [Early, cls]
  | ready =>
    right; rw [dispatch_ready hp]
    refine ⟨by simp [Early, cls], ?_⟩
    split
    · split <;> simp [Early, cls]
    · split <;> simp [Early, cls]
  | _ => rw [hp] at rd; simp [reading_def] at rd

theorem cls_step_early {c c'} (st : ClsStep c c') (e : c' = .attest ∨ c' = .attested) :
    c = .attest ∨ c = .attested := by
  cases st <;> simp_all

theorem attest_step_cls {c'} (st : ClsStep .attest c') : c' = .attest ∨ c' = .done := by
  cases st <;> simp

theorem cls_of_base_drawing {ch n} : ∀ {p : Phase}, base p = .drawing ch n → cls p = .attested := by
  intro p; induction p with
  | sending f q ih => intro h; exact ih h
  | drawing => intro _; rfl
  | _ => intro h; simp [base] at h

theorem cls_of_base_nsm {sk} : ∀ {p : Phase}, base p = .nsm sk → cls p = .attested := by
  intro p; induction p with
  | sending f q ih => intro h; exact ih h
  | nsm => intro _; rfl
  | _ => intro h; simp [base] at h

/-- The class of one session step, through its advance and the at most one dispatch. -/
theorem step_cases (s : Session) (input : Input) :
    (step s input).phase = (Adv s input).phase ∨ (step s input).phase = .truncating ∨
      ∃ f rest, Reading (Adv s input).phase = true ∧
        (step s input).phase = (Dispatch {Adv s input with pending := rest} f).phase := by
  unfold step
  generalize Adv s input = a
  obtain ⟨fs, t, c, res⟩ := drain_consumes (a.pending.size / 8 + 1) a
  rcases res with res | res
  · rw [res]
    rcases c.short with ⟨_, rfl⟩ | ⟨f, rest, head, _, rfl⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨f, rest, head.reading, rfl⟩)
  · rw [res, pause_def]; exact .inr (.inl rfl)

/-- A session that has ended stays ended. -/
theorem session_done_step (h : cls s.phase = .done) : cls (step s input).phase = .done := by
  have adv := done_step (h ▸ advance_cls s input)
  rcases step_cases s input with e | e | ⟨f, rest, rd, e⟩
  · rw [e]; exact adv
  · rw [e]; rfl
  · rw [not_reading_done adv] at rd; cases rd

/-- A session past the early phases never returns to them. -/
theorem late_step (h : ¬ Early s.phase) : ¬ Early (step s input).phase := by
  have adv : ¬ Early (Adv s input).phase := by
    intro e
    exact h (cls_step_early (advance_cls s input) e)
  rcases step_cases s input with e | e | ⟨f, rest, rd, e⟩
  · rw [e]; exact adv
  · rw [e]; simp [Early, cls]
  · rw [e]
    rcases dispatch_cls (t := {Adv s input with pending := rest}) rd f with ⟨at_, _⟩ | ⟨_, late⟩
    · exact absurd (.inl (by rw [show (Adv s input).phase = .attest from at_]; rfl)) adv
    · exact late

theorem step_quiet (rd : Reading (Adv s input).phase = false) :
    (step s input).phase = (Adv s input).phase ∨ (step s input).phase = .truncating := by
  rcases step_cases s input with e | e | ⟨f, rest, r, _⟩
  · exact .inl e
  · exact .inr e
  · rw [rd] at r; cases r

/-- An early session either stays early, ends, or sends its document before LOAD. -/
theorem early_step (h : Early s.phase) :
    Early (step s input).phase ∨ cls (step s input).phase = .done ∨
      ∃ sk raw doc, s.phase = .nsm sk ∧ input = .nsm raw ∧ document raw = some doc ∧
        (step s input).phase = .sending ⟨0x81, doc⟩ (.load sk) := by
  have trunc : cls Phase.truncating = .done := rfl
  rcases h with c | c
  · -- ATTEST: the advance stays in ATTEST or ends; a dispatch stays early.
    have st := advance_cls s input
    rw [c] at st
    rcases step_cases s input with e | e | ⟨f, rest, rd, e⟩
    · rw [e]; rcases attest_step_cls st with x | x
      · exact .inl (.inl x)
      · exact .inr (.inl x)
    · rw [e]; exact .inr (.inl rfl)
    · rw [e]
      rcases dispatch_cls (t := {Adv s input with pending := rest}) rd f with ⟨_, early, _⟩ | ⟨late, _⟩
      · exact .inl early
      · exfalso; apply late; rcases attest_step_cls st with x | x
        · exact .inl x
        · exact absurd rd (by rw [not_reading_done x]; simp)
  · rcases adv_attested (input := input) s.phase s rfl c with ⟨ca, _⟩ | ca | ⟨_, _, _, _, _, b⟩ | ⟨_, _, sk, _, e⟩ |
        ⟨sk, raw, doc, hs, hi, hd, e⟩
    · rcases step_quiet (not_reading_attested ca) with e | e <;> rw [e]
      · exact .inl (.inr ca)
      · exact .inr (.inl trunc)
    · rcases step_quiet (not_reading_done ca) with e | e <;> rw [e]
      · exact .inr (.inl ca)
      · exact .inr (.inl trunc)
    · have ca := cls_of_base_drawing b
      rcases step_quiet (not_reading_attested ca) with e | e <;> rw [e]
      · exact .inl (.inr ca)
      · exact .inr (.inl trunc)
    · have ca : cls (Adv s input).phase = .attested := by rw [e]; rfl
      rcases step_quiet (not_reading_attested ca) with e' | e' <;> rw [e']
      · exact .inl (.inr ca)
      · exact .inr (.inl trunc)
    · have rd : Reading (Adv s input).phase = false := by rw [e]; rfl
      rcases step_quiet rd with e' | e' <;> rw [e']
      · exact .inr (.inr ⟨sk, raw, doc, hs, hi, hd, e⟩)
      · exact .inr (.inl trunc)

/-- An early session in the NSM phase for `sk` stays there while it stays early. -/
theorem nsm_step {sk} (h : base s.phase = .nsm sk) (early : Early (step s input).phase) :
    base (step s input).phase = .nsm sk := by
  have notEarly : ¬ Early Phase.truncating := by simp [Early, cls]
  rcases adv_attested (input := input) s.phase s rfl (cls_of_base_nsm h) with ⟨ca, b⟩ | ca |
      ⟨_, _, _, _, b, _⟩ | ⟨_, _, _, b, _⟩ | ⟨sk', raw, doc, hs, hi, hd, e⟩
  · rcases step_quiet (not_reading_attested ca) with e | e <;> rw [e] at early ⊢
    · exact b.trans h
    · exact absurd early notEarly
  · rcases step_quiet (not_reading_done ca) with e | e <;> rw [e] at early
    · rcases early with x | x <;> rw [ca] at x <;> cases x
    · exact absurd early notEarly
  · rw [h] at b; cases b
  · rw [h] at b; cases b
  · have rd : Reading (Adv s input).phase = false := by rw [e]; rfl
    rcases step_quiet rd with e' | e' <;> rw [e'] at early
    · rw [e] at early; rcases early with x | x <;> cases x
    · exact absurd early notEarly

theorem early_keyOf {p : Phase} (h : Early p) : keyOf p = none := by
  cases k : keyOf p with
  | none => rfl
  | some sk => have := cls_of_keyOf k; rcases h with e | e <;> rw [this] at e <;> cases e

end ProvableZdr.Gate.Contracts.Reply
