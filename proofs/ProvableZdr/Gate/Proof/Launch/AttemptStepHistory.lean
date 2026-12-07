import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory

/-! # Single-edge attempt evolution and attempt-window history

Proves `StepEvo` across `observe` (assuming `MInv`, `WindowInv`, and `Send82Quiet`) and exports
the attempt-window theorems consumed by the marker-trace premises (`AttemptBeginNoChild`,
`AttemptPriorForksFail`, status pipe birth, suffix pipe/child constancy, suffix no-fork) and
`ForkFacts` (`beforeFork`, `uniqueKill`, `lifetime`). -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-! ## Terminal phases (sticky across `step`; entered on `.waitError`; forbid `fork`) -/

def isTerminalPhase : Phase → Bool
  | .truncating | .retryTruncate | .paused => true
  | _ => false

private theorem isTerminalPhase_reading {p : Phase} (h : isTerminalPhase p = true) :
    Reading p = false := by
  cases p <;> simp [isTerminalPhase, reading_def] at h ⊢

private theorem isTerminalPhase_advance {s : Session} (input : Input)
    (h : isTerminalPhase s.phase = true) :
    isTerminalPhase (Advance s input).phase = true := by
  rw [advance_def]
  cases hsp : s.phase <;> rw [hsp] at h <;> try (cases h)
  all_goals
    cases input with
    | truncateResult tr => cases tr <;> simp [isTerminalPhase, emit_def, hsp]
    | _ => simp [isTerminalPhase, emit_def, hsp]

theorem isTerminalPhase_step {s : Session} (input : Input)
    (h : isTerminalPhase s.phase = true) :
    isTerminalPhase (step s input).phase = true := by
  have ha := isTerminalPhase_advance input h
  rw [step_eq_advance s input (isTerminalPhase_reading ha)]
  exact ha

theorem isTerminalPhase_step_waitError (s : Session) :
    isTerminalPhase (step s .waitError).phase = true := by
  have ha : isTerminalPhase (Advance s .waitError).phase = true := by
    rw [advance_def]
    cases hsp : s.phase <;> simp [isTerminalPhase, pause_def, hsp]
  rw [step_eq_advance s .waitError (isTerminalPhase_reading ha)]
  exact ha

/-! ## `LoopStay`: sub-steps inside `observe` before the syscall tail (`acceptBytes`, `feed .nsm`) -/

/-- Relation across `acceptBytes` and `feed _ (.nsm _)` inside one `observe` call. -/
structure LoopStay (a b : Monitor) : Prop where
  pos : b.pos = a.pos
  size_le : a.attempts.size ≤ b.attempts.size
  inactive_eq : ∀ j, a.active ≠ some j → j < a.attempts.size → b.attempts[j]? = a.attempts[j]?
  active_new : ∀ j, b.active = some j → a.active = some j ∨ a.attempts.size ≤ j
  pushed : ∀ j q, a.attempts.size ≤ j → b.attempts[j]? = some q →
    q.beginAt = a.pos ∧ q.child = none ∧ q.waited = none ∧ q.t = none ∧ q.pipes = #[]
  active_stays : ∀ i, a.active = some i → b.active = some i
  active_kept : ∀ i q, a.active = some i → a.attempts[i]? = some q →
    ∃ q', b.attempts[i]? = some q' ∧
      q'.beginAt = q.beginAt ∧ q'.finishAt = q.finishAt ∧
      q'.child = q.child ∧ q'.waited = q.waited ∧ q'.t = q.t ∧ q'.pipes = q.pipes
  term_mono : isTerminalPhase a.session.phase = true → isTerminalPhase b.session.phase = true

namespace LoopStay

theorem refl (a : Monitor) : LoopStay a a :=
  ⟨rfl, Nat.le_refl _, fun _ _ _ => rfl, fun _ h => Or.inl h,
   fun j _ hge hq => absurd (Array.getElem?_eq_some_iff.mp hq).1 (by omega),
   fun _ h => h,
   fun _ q _ hq => ⟨q, hq, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   id⟩

theorem congr_right {a b c : Monitor} (h : LoopStay a b)
    (hatt : c.attempts = b.attempts) (hact : c.active = b.active) (hpos : c.pos = b.pos)
    (hses : c.session = b.session) : LoopStay a c := by
  refine ⟨hpos.trans h.pos, by rw [hatt]; exact h.size_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hne hlt; rw [hatt]; exact h.inactive_eq j hne hlt
  · intro j hj; rw [hact] at hj; exact h.active_new j hj
  · intro j q hge hq; rw [hatt] at hq; exact h.pushed j q hge hq
  · intro i hi; rw [hact]; exact h.active_stays i hi
  · intro i q hi hq; rw [hatt]; exact h.active_kept i q hi hq
  · intro ht; rw [hses]; exact h.term_mono ht

theorem trans {a b c : Monitor} (hab : LoopStay a b) (hbc : LoopStay b c) : LoopStay a c := by
  refine ⟨hbc.pos.trans hab.pos, Nat.le_trans hab.size_le hbc.size_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hne hlt
    have hbne : b.active ≠ some j := fun h => by
      rcases hab.active_new j h with h1 | h2
      · exact hne h1
      · omega
    exact (hbc.inactive_eq j hbne (Nat.lt_of_lt_of_le hlt hab.size_le)).trans (hab.inactive_eq j hne hlt)
  · intro j hj
    rcases hbc.active_new j hj with h1 | h2
    · exact hab.active_new j h1
    · exact Or.inr (Nat.le_trans hab.size_le h2)
  · intro j q hge hq
    by_cases hlt : j < b.attempts.size
    · cases hbq : b.attempts[j]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hbq) (by omega)
      | some qb =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := hab.pushed j qb hge hbq
        by_cases hba : b.active = some j
        · obtain ⟨qc, hqc, g1, _, g3, g4, g5, g6⟩ := hbc.active_kept j qb hba hbq
          rw [hq] at hqc; cases hqc
          exact ⟨g1.trans h1, g3.trans h2, g4.trans h3, g5.trans h4, g6.trans h5⟩
        · have heq := hbc.inactive_eq j hba hlt
          rw [hq, hbq] at heq; cases heq
          exact ⟨h1, h2, h3, h4, h5⟩
    · have ⟨g1, g2, g3, g4, g5⟩ := hbc.pushed j q (by omega) hq
      exact ⟨g1.trans hab.pos, g2, g3, g4, g5⟩
  · intro i hi; exact hbc.active_stays i (hab.active_stays i hi)
  · intro i q hi hq
    obtain ⟨qb, hqb, h1, h2, h3, h4, h5, h6⟩ := hab.active_kept i q hi hq
    obtain ⟨qc, hqc, g1, g2, g3, g4, g5, g6⟩ := hbc.active_kept i qb (hab.active_stays i hi) hqb
    exact ⟨qc, hqc, g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩
  · intro ht; exact hbc.term_mono (hab.term_mono ht)

theorem modifyAttempt_step {a : Monitor} {f : Attempt → Attempt}
    (hkeep : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt ∧
      (f q).child = q.child ∧ (f q).waited = q.waited ∧ (f q).t = q.t ∧ (f q).pipes = q.pipes) :
    LoopStay a (ModifyAttempt a f) := by
  have hsz : (ModifyAttempt a f).attempts.size = a.attempts.size := by
    rw [modifyAttempt_def]; split <;> simp
  have hpos : (ModifyAttempt a f).pos = a.pos := modifyAttempt_pos a f
  refine ⟨hpos, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hne _; rw [modifyAttempt_get, ite_eq_right hne]
  · intro j hj; rw [modifyAttempt_active] at hj; exact Or.inl hj
  · intro j q hge hq
    have hlt := (Array.getElem?_eq_some_iff.mp hq).1; omega
  · intro i hi; rw [modifyAttempt_active]; exact hi
  · intro i q hi hq
    refine ⟨f q, by rw [modifyAttempt_get, ite_eq_left hi, hq]; rfl, hkeep q⟩
  · intro ht; rw [modifyAttempt_session]; exact ht

theorem acceptBytes_step (a : Monitor) (bs : ByteArray) :
    LoopStay a (Spec.Gate.acceptBytes a bs) := by
  unfold Spec.Gate.acceptBytes
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact LoopStay.refl a
    | exact (LoopStay.refl a).congr_right rfl rfl rfl rfl
    | (refine LoopStay.trans ?_ (LoopStay.modifyAttempt_step (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
       exact (LoopStay.refl a).congr_right rfl rfl rfl rfl)

private theorem push_new_step {a : Monitor} {s : Session} {i : Nat}
    (hnone : a.active = none) (hi : i = a.attempts.size)
    (hterm : isTerminalPhase a.session.phase = true → isTerminalPhase s.phase = true) :
    LoopStay a {a with session := s, active := some i, attempts := a.attempts.push {beginAt := a.pos}} := by
  refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_, hterm⟩
  · intro j _ hlt
    change (a.attempts.push {beginAt := a.pos})[j]? = a.attempts[j]?
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  · intro j hj
    change some i = some j at hj
    cases hj; exact Or.inr (by omega)
  · intro j q hge hq
    change (a.attempts.push {beginAt := a.pos})[j]? = some q at hq
    rw [Array.getElem?_push] at hq
    split at hq
    · cases hq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hlt := (Array.getElem?_eq_some_iff.mp hq).1; omega
  · intro k hk; rw [hnone] at hk; cases hk
  · intro k _ hk _; rw [hnone] at hk; cases hk

private theorem session_only_step {a b : Monitor}
    (hatt : b.attempts = a.attempts) (hact : b.active = a.active) (hpos : b.pos = a.pos)
    (hterm : isTerminalPhase a.session.phase = true → isTerminalPhase b.session.phase = true) :
    LoopStay a b := by
  refine ⟨hpos, by rw [hatt]; exact Nat.le_refl _, fun _ _ _ => by rw [hatt], fun _ h => Or.inl (hact ▸ h),
    fun j _ hge hq => absurd (by rw [hatt] at hq; exact (Array.getElem?_eq_some_iff.mp hq).1) (by omega),
    fun _ h => hact.trans h, fun _ q _ hq => ⟨q, by rw [hatt]; exact hq, rfl, rfl, rfl, rfl, rfl, rfl⟩, hterm⟩

theorem feed_non_sent_step (a : Monitor) (input : Input) (hns : NonSent input) :
    LoopStay a (Feed a input) := by
  have hterm : isTerminalPhase a.session.phase = true → isTerminalPhase (step a.session input).phase = true :=
    isTerminalPhase_step input
  rw [feed_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact hns.elim
    | exact session_only_step rfl rfl rfl hterm
    | (rename_i i _ hnone hne
       exact push_new_step (Option.isNone_iff_eq_none.mp hnone) (by simpa using hne) hterm)

end LoopStay

/-! ## `QuietEvo`: single sub-step that does not run `requestStep` (may close active attempt) -/

structure QuietEvo (a b : Monitor) : Prop where
  pos : b.pos = a.pos
  size_le : a.attempts.size ≤ b.attempts.size
  inactive_eq : ∀ j, a.active ≠ some j → j < a.attempts.size → b.attempts[j]? = a.attempts[j]?
  active_new : ∀ j, b.active = some j → a.active = some j ∨ a.attempts.size ≤ j
  pushed : ∀ j q, a.attempts.size ≤ j → b.attempts[j]? = some q →
    q.beginAt = a.pos ∧ q.child = none ∧ q.waited = none ∧ q.t = none ∧ q.pipes = #[]
  active_kept : ∀ i q, a.active = some i → a.attempts[i]? = some q →
    ∃ q', b.attempts[i]? = some q' ∧
      q'.beginAt = q.beginAt ∧
      (q'.finishAt = none ∨ q'.finishAt = some a.pos) ∧
      q'.child = q.child ∧ q'.waited = q.waited ∧ q'.t = q.t ∧ q'.pipes = q.pipes
  term_mono : isTerminalPhase a.session.phase = true → isTerminalPhase b.session.phase = true

namespace QuietEvo

theorem of_loopStay {p : Nat} {a b : Monitor} (hw : WindowInv p a) (h : LoopStay a b) :
    QuietEvo a b := by
  refine ⟨h.pos, h.size_le, h.inactive_eq, h.active_new, h.pushed, ?_, h.term_mono⟩
  intro i q hi hq
  obtain ⟨q', hq', h1, h2, h3, h4, h5, h6⟩ := h.active_kept i q hi hq
  have hopen : q.finishAt = none := (hw.open_iff i q hq).mpr hi
  exact ⟨q', hq', h1, Or.inl (h2.trans hopen), h3, h4, h5, h6⟩

theorem congr_right {a b c : Monitor} (h : QuietEvo a b)
    (hatt : c.attempts = b.attempts) (hact : c.active = b.active) (hpos : c.pos = b.pos)
    (hses : c.session = b.session) : QuietEvo a c := by
  refine ⟨hpos.trans h.pos, by rw [hatt]; exact h.size_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hne hlt; rw [hatt]; exact h.inactive_eq j hne hlt
  · intro j hj; rw [hact] at hj; exact h.active_new j hj
  · intro j q hge hq; rw [hatt] at hq; exact h.pushed j q hge hq
  · intro i q hi hq; rw [hatt]; exact h.active_kept i q hi hq
  · intro ht; rw [hses]; exact h.term_mono ht

theorem trans {a b c : Monitor} (hab : QuietEvo a b) (hbc : QuietEvo b c) : QuietEvo a c := by
  refine ⟨hbc.pos.trans hab.pos, Nat.le_trans hab.size_le hbc.size_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hne hlt
    have hbne : b.active ≠ some j := fun h => by
      rcases hab.active_new j h with h1 | h2
      · exact hne h1
      · omega
    exact (hbc.inactive_eq j hbne (Nat.lt_of_lt_of_le hlt hab.size_le)).trans (hab.inactive_eq j hne hlt)
  · intro j hj
    rcases hbc.active_new j hj with h1 | h2
    · exact hab.active_new j h1
    · exact Or.inr (Nat.le_trans hab.size_le h2)
  · intro j q hge hq
    by_cases hlt : j < b.attempts.size
    · cases hbq : b.attempts[j]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hbq) (by omega)
      | some qb =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := hab.pushed j qb hge hbq
        by_cases hba : b.active = some j
        · obtain ⟨qc, hqc, g1, _, g3, g4, g5, g6⟩ := hbc.active_kept j qb hba hbq
          rw [hq] at hqc; cases hqc
          exact ⟨g1.trans h1, g3.trans h2, g4.trans h3, g5.trans h4, g6.trans h5⟩
        · have heq := hbc.inactive_eq j hba hlt
          rw [hq, hbq] at heq; cases heq
          exact ⟨h1, h2, h3, h4, h5⟩
    · have ⟨g1, g2, g3, g4, g5⟩ := hbc.pushed j q (by omega) hq
      exact ⟨g1.trans hab.pos, g2, g3, g4, g5⟩
  · intro i q hi hq
    obtain ⟨qb, hqb, h1, h2, h3, h4, h5, h6⟩ := hab.active_kept i q hi hq
    by_cases hba : b.active = some i
    · obtain ⟨qc, hqc, g1, g2, g3, g4, g5, g6⟩ := hbc.active_kept i qb hba hqb
      exact ⟨qc, hqc, g1.trans h1,
        g2.elim Or.inl (fun hf => Or.inr (hf.trans (congrArg some hab.pos))),
        g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩
    · have hlt : i < b.attempts.size := (Array.getElem?_eq_some_iff.mp hqb).1
      exact ⟨qb, (hbc.inactive_eq i hba hlt).trans hqb, h1, h2, h3, h4, h5, h6⟩
  · intro ht; exact hbc.term_mono (hab.term_mono ht)

theorem feed_sent_step {p : Nat} {a : Monitor} (hw : WindowInv p a) (hm : MInv a)
    (hsq : Send82Quiet a) (complete : Bool) : QuietEvo a (Feed a (.sent complete)) := by
  have hterm : isTerminalPhase a.session.phase = true →
      isTerminalPhase (step a.session (.sent complete)).phase = true :=
    isTerminalPhase_step (.sent complete)
  have hclose : QuietEvo a {ModifyAttempt {a with session := step a.session (.sent complete), sentBytes := 0}
      (fun q => {q with finishAt := some a.pos}) with active := none} := by
    have hsz : (ModifyAttempt {a with session := step a.session (.sent complete), sentBytes := 0}
        (fun q => {q with finishAt := some a.pos})).attempts.size = a.attempts.size := by
      rw [modifyAttempt_def]; split <;> simp
    have hpos : (ModifyAttempt {a with session := step a.session (.sent complete), sentBytes := 0}
        (fun q => {q with finishAt := some a.pos})).pos = a.pos := modifyAttempt_pos _ _
    have hses : (ModifyAttempt {a with session := step a.session (.sent complete), sentBytes := 0}
        (fun q => {q with finishAt := some a.pos})).session = step a.session (.sent complete) :=
      modifyAttempt_session _ _
    refine ⟨hpos, by change a.attempts.size ≤ (ModifyAttempt _ _).attempts.size; omega, ?_, by simp, ?_, ?_, ?_⟩
    · intro j hne _
      change (ModifyAttempt {a with session := step a.session (.sent complete), sentBytes := 0} _).attempts[j]? = a.attempts[j]?
      rw [modifyAttempt_get, ite_eq_right hne]
    · intro j q hge hq
      have hlt := (Array.getElem?_eq_some_iff.mp hq).1
      change j < (ModifyAttempt _ _).attempts.size at hlt; omega
    · intro i q hi hq
      refine ⟨{q with finishAt := some a.pos}, ?_, rfl, Or.inr rfl, rfl, rfl, rfl, rfl⟩
      change (ModifyAttempt {a with session := step a.session (.sent complete), sentBytes := 0} _).attempts[i]? = _
      rw [modifyAttempt_get, ite_eq_left hi, hq]; rfl
    · intro ht; change isTerminalPhase (ModifyAttempt _ _).session.phase = true
      rw [hses]; exact hterm ht
  have hpush_of_none : ∀ (i : Nat) (hnone : a.active = none) (hi : i = a.attempts.size),
      QuietEvo a {a with session := step a.session (.sent complete), sentBytes := 0, active := some i, attempts := a.attempts.push {beginAt := a.pos}} := by
    intro i hnone hi
    refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, hterm⟩
    · intro j _ hlt
      change (a.attempts.push {beginAt := a.pos})[j]? = a.attempts[j]?
      rw [Array.getElem?_push, ite_eq_right (by omega)]
    · intro j hj; change some i = some j at hj; cases hj; exact Or.inr (by omega)
    · intro j q hge hq
      change (a.attempts.push {beginAt := a.pos})[j]? = some q at hq
      rw [Array.getElem?_push] at hq
      split at hq
      · cases hq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have hlt := (Array.getElem?_eq_some_iff.mp hq).1; omega
    · intro k _ hk _; rw [hnone] at hk; cases hk
  rw [feed_def]
  simp only [Id.run, pure]
  split
  · rename_i f next hph
    split
    · rename_i h82
      split
      · rename_i keys i hst
        split
        · split
          · exact hclose.congr_right rfl rfl rfl rfl
          · rename_i hne
            cases hact : a.active with
            | none =>
              have hi : i = a.attempts.size := by simpa using hne
              exact (hpush_of_none i hact hi).congr_right rfl rfl (modifyAttempt_pos _ _)
                (modifyAttempt_session _ _)
            | some idx =>
              obtain ⟨q, _, hpok⟩ := hm.active idx hact
              rw [hph] at hpok
              have hk : f.kind = 0x82 := beq_iff_eq.mp h82
              exact (sent_not_starting hph hpok.2.1 (hsq f next hph hk) keys i hst).elim
        · exact hclose.congr_right rfl rfl rfl rfl
      · exact hclose.congr_right rfl rfl rfl rfl
    · repeat' split
      all_goals first
        | exact of_loopStay hw (LoopStay.session_only_step rfl rfl rfl hterm)
        | (rename_i i _ hnone hne
           have hnone' : a.active = none := Option.isNone_iff_eq_none.mp hnone
           have hi : i = a.attempts.size := by simpa using hne
           exact hpush_of_none i hnone' hi)
  · repeat' split
    all_goals first
      | exact of_loopStay hw (LoopStay.session_only_step rfl rfl rfl hterm)
      | (rename_i i _ hnone hne
         have hnone' : a.active = none := Option.isNone_iff_eq_none.mp hnone
         have hi : i = a.attempts.size := by simpa using hne
         exact (hpush_of_none i hnone' hi).congr_right rfl rfl rfl rfl)

private theorem feed_congr_ns {p : Nat} {a b : Monitor} (hw : WindowInv p a)
    (hatt : b.attempts = a.attempts) (hact : b.active = a.active) (hpos : b.pos = a.pos)
    (hses : b.session = a.session) (inp : Input) (hns : NonSent inp) :
    QuietEvo a (Feed b inp) :=
  of_loopStay hw
    (((LoopStay.refl a).congr_right hatt hact hpos hses).trans (LoopStay.feed_non_sent_step b inp hns))

theorem fileStep_step {p : Nat} {a : Monitor} (hw : WindowInv p a) (e : Edge) (c : Call) (n : Int) :
    QuietEvo a (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run, pure]
  repeat' split
  all_goals first
    | exact of_loopStay hw (LoopStay.refl a)
    | exact (of_loopStay hw (LoopStay.refl a)).congr_right rfl rfl rfl rfl
    | exact of_loopStay hw (LoopStay.feed_non_sent_step a _ trivial)
    | (apply feed_congr_ns hw; rfl; rfl; rfl; rfl; exact trivial)

end QuietEvo

/-! ## `StepEvo`: full single-edge evolution of `observe m a e` (when valid) -/

structure StepEvo (e : Edge) (a b : Monitor) : Prop where
  pos : b.pos = a.pos
  size_le : a.attempts.size ≤ b.attempts.size
  inactive_eq : ∀ j, a.active ≠ some j → j < a.attempts.size → b.attempts[j]? = a.attempts[j]?
  active_new : ∀ j, b.active = some j → a.active = some j ∨ a.attempts.size ≤ j
  pushed : ∀ j q, a.attempts.size ≤ j → b.attempts[j]? = some q →
    q.beginAt = a.pos ∧ q.child = none ∧ q.waited = none ∧ q.pipes.size ≤ 1
  fresh_stay : ∀ i q, a.active = some i → a.attempts[i]? = some q →
    q.t = none → q.child = none → q.waited = none →
    ∀ q', b.attempts[i]? = some q' → q'.child = none ∧ q'.waited = none
  active_evo : ∀ i q, a.active = some i → a.attempts[i]? = some q →
    ∃ q', b.attempts[i]? = some q' ∧
      q'.beginAt = q.beginAt ∧
      (q'.finishAt = none ∨ q'.finishAt = some a.pos) ∧
      (q.child.isSome = true → q'.child = q.child) ∧
      (q.child = none → q'.child ≠ none →
        ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some n ∧ n > 0 ∧
          q'.child = some ⟨n.toNat⟩) ∧
      (∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → n > 0 →
        q.child = none ∧ q'.child = some ⟨n.toNat⟩) ∧
      (q.child.isSome = true → ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 →
        c.result = some n → False) ∧
      (q.child = none → ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 62) ∧
      (q.child = none → ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 61 → c.result = some n →
        isTerminalPhase b.session.phase = true) ∧
      (q'.pipes = q.pipes ∨
        (q.child = none ∧ q.pipes.size < 3 ∧
          ∃ c id, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 293 ∧ createdPipe e c = some id ∧
            q'.pipes = q.pipes.push id))
  term_mono : isTerminalPhase a.session.phase = true → isTerminalPhase b.session.phase = true
  term_no_fork : isTerminalPhase a.session.phase = true →
    ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False

private structure StepTarget (e : Edge) (a b : Monitor) : Prop where
  ok : b.valid = true → StepEvo e a b

private theorem stepTarget_invalid {e : Edge} {a b : Monitor} (hf : b.valid = false) :
    StepTarget e a b :=
  ⟨fun hv => Bool.noConfusion (hf.symm.trans hv)⟩

private theorem stepTarget_of_jp {e : Edge} {a : Monitor} {J : PUnit → Id Monitor} {r : PUnit}
    (hJ : ∀ r, StepTarget e a (J r)) : StepTarget e a (J r) :=
  hJ r

/-- Any `QuietEvo` step on an edge whose call (if PID 1) is not a completed `57`/`61` and not `62`
    gives `StepEvo`. -/
private theorem stepEvo_of_quiet {e : Edge} {a b : Monitor}
    (hq : QuietEvo a b)
    (h57 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (h61 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 61 → c.result = some n → False)
    (h62 : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 62 →
      ∀ i q, a.active = some i → a.attempts[i]? = some q → q.child = none → False) :
    StepEvo e a b := by
  refine ⟨hq.pos, hq.size_le, hq.inactive_eq, hq.active_new, ?_, ?_, ?_, hq.term_mono, ?_⟩
  · intro j q hge hget
    obtain ⟨h1, h2, h3, _, h5⟩ := hq.pushed j q hge hget
    exact ⟨h1, h2, h3, by simp [h5]⟩
  · intro i q hi hget _ hc hw q' hq'
    obtain ⟨q'', hq'', _, _, hch, hwa, _, _⟩ := hq.active_kept i q hi hget
    rw [hq'] at hq''; cases hq''
    exact ⟨hch.trans hc, hwa.trans hw⟩
  · intro i q hi hget
    obtain ⟨q', hq', h1, h2, h3, _, _, h6⟩ := hq.active_kept i q hi hget
    refine ⟨q', hq', h1, h2, fun _ => h3,
      fun hc hne => (hne (h3.trans hc)).elim,
      fun c n hc hw hnr hres _ => (h57 c n hc hw hnr hres).elim,
      fun _ c n hc hw hnr hres => h57 c n hc hw hnr hres,
      fun hc c hcall hw hnr => h62 c hcall hw hnr i q hi hget hc,
      fun _ c n hc hw hnr hres => (h61 c n hc hw hnr hres).elim,
      Or.inl h6⟩
  · intro _ c n hc hw hnr hres; exact h57 c n hc hw hnr hres

private theorem stepTarget_of_quiet {e : Edge} {a b : Monitor}
    (hq : QuietEvo a b)
    (h57 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (h61 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 61 → c.result = some n → False)
    (h62 : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 62 →
      ∀ i q, a.active = some i → a.attempts[i]? = some q → q.child = none → False) :
    StepTarget e a b :=
  ⟨fun _ => stepEvo_of_quiet hq h57 h61 h62⟩

private theorem stepTarget_of_mod_sp {p : Nat} {e : Edge} {a : Monitor} {f : Attempt → Attempt}
    (hw : WindowInv p a)
    (h57 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (h61 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 61 → c.result = some n → False)
    (h62 : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 62 →
      ∀ i q, a.active = some i → a.attempts[i]? = some q → q.child = none → False)
    (hkeep : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt ∧
      (f q).child = q.child ∧ (f q).waited = q.waited ∧ (f q).t = q.t ∧ (f q).pipes = q.pipes) :
    StepTarget e a (ModifyAttempt a f) :=
  stepTarget_of_quiet (QuietEvo.of_loopStay hw (LoopStay.modifyAttempt_step hkeep)) h57 h61 h62

private theorem stepTarget_of_feed_ns {p : Nat} {e : Edge} {a : Monitor} {inp : Input}
    (hw : WindowInv p a) (hns : NonSent inp)
    (h57 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (h61 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 61 → c.result = some n → False)
    (h62 : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 62 →
      ∀ i q, a.active = some i → a.attempts[i]? = some q → q.child = none → False) :
    StepTarget e a (Feed a inp) :=
  stepTarget_of_quiet (QuietEvo.of_loopStay hw (LoopStay.feed_non_sent_step a inp hns)) h57 h61 h62

private theorem stepTarget_of_feed_mod_ns {p : Nat} {e : Edge} {a : Monitor} {f : Attempt → Attempt}
    {inp : Input} (hw : WindowInv p a) (hns : NonSent inp)
    (h57 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (h61 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 61 → c.result = some n → False)
    (h62 : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 62 →
      ∀ i q, a.active = some i → a.attempts[i]? = some q → q.child = none → False)
    (hkeep : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt ∧
      (f q).child = q.child ∧ (f q).waited = q.waited ∧ (f q).t = q.t ∧ (f q).pipes = q.pipes) :
    StepTarget e a (Feed (ModifyAttempt a f) inp) :=
  stepTarget_of_quiet
    (QuietEvo.of_loopStay hw (LoopStay.trans (LoopStay.modifyAttempt_step hkeep)
      (LoopStay.feed_non_sent_step _ inp hns)))
    h57 h61 h62

private theorem stepTarget_of_feed_congr_mod_ns {p : Nat} {e : Edge} {a : Monitor}
    {f : Attempt → Attempt} {tk : Bool} {inp : Input} (hw : WindowInv p a) (hns : NonSent inp)
    (h57 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (h61 : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 61 → c.result = some n → False)
    (h62 : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 62 →
      ∀ i q, a.active = some i → a.attempts[i]? = some q → q.child = none → False)
    (hkeep : ∀ q, (f q).beginAt = q.beginAt ∧ (f q).finishAt = q.finishAt ∧
      (f q).child = q.child ∧ (f q).waited = q.waited ∧ (f q).t = q.t ∧ (f q).pipes = q.pipes) :
    StepTarget e a (Feed {ModifyAttempt a f with terminalKill := tk} inp) := by
  have h1 : LoopStay a {ModifyAttempt a f with terminalKill := tk} :=
    (LoopStay.modifyAttempt_step hkeep).congr_right rfl rfl rfl rfl
  exact stepTarget_of_quiet
    (QuietEvo.of_loopStay hw (LoopStay.trans h1 (LoopStay.feed_non_sent_step _ inp hns)))
    h57 h61 h62

private theorem no_call_of_nr {e : Edge} {c : Call} {k : Nat}
    (hc : e.call = some c) (hne : c.nr ≠ k) :
    ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = k → False := by
  intro c' hc' _ hnr; rw [hc] at hc'; cases hc'; exact hne hnr

private theorem no_res_of_nr {e : Edge} {c : Call} {k : Nat}
    (hc : e.call = some c) (hne : c.nr ≠ k) :
    ∀ c' n', e.call = some c' → c'.tid = pid1 → c'.nr = k → c'.result = some n' → False := by
  intro c' _ hc' _ hnr _; rw [hc] at hc'; cases hc'; exact hne hnr

set_option maxHeartbeats 400000 in
private theorem stepEvo_requestStep {p : Nat} {a : Monitor} {q : Attempt} {e : Edge} {c : Call}
    {n : Int} {i : Nat} (hm : MInv a) (hw : WindowInv p a)
    (hact : a.active = some i) (hget : a.attempts[i]? = some q)
    (hcall : e.call = some c) (hwho : c.tid = pid1) (hres : c.result = some n) :
    StepTarget e a (RequestStep a q e c n) := by
  have hopen : q.finishAt = none := (hw.open_iff i q hget).mpr hact
  rw [requestStep_def]
  generalize requestDeadlines = rd
  unfold Id.run
  mon_have_step
  split
  · -- 293
    rename_i hnr
    have h57 := no_res_of_nr hcall (by omega : c.nr ≠ 57)
    have h61 := no_res_of_nr hcall (by omega : c.nr ≠ 61)
    have h62 : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
        ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False :=
      fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hcall (by omega : c.nr ≠ 62) c' hc' hw' hnr'
    dsimp only [pure]
    split
    · rename_i keys idx hph
      split
      · exact stepTarget_invalid rfl
      · rename_i hge
        split
        · apply stepTarget_of_mod_sp hw h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split
          · rename_i id hcre
            refine ⟨fun _ => ?_⟩
            have hlt : q.pipes.size < 3 := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hge; omega
            have hqchild : q.child = none := by
              obtain ⟨q', hq', hpok⟩ := hm.active i hact
              rw [hget] at hq'; cases hq'; rw [hph] at hpok; exact hpok.1
            have hsz : (ModifyAttempt a fun x => {x with pipes := x.pipes.push id}).attempts.size = a.attempts.size := by
              rw [modifyAttempt_def]; split <;> simp
            refine ⟨modifyAttempt_pos a _, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j hne _; rw [modifyAttempt_get, ite_eq_right hne]
            · intro j hj; rw [modifyAttempt_active] at hj; exact Or.inl hj
            · intro j q' hge' hq'; have := (Array.getElem?_eq_some_iff.mp hq').1; omega
            · intro j q' hj hq' _ hc hw q'' hq''
              rw [modifyAttempt_get, ite_eq_left hj, hq'] at hq''; cases hq''; exact ⟨hc, hw⟩
            · intro j q' hj hq'
              rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'
              refine ⟨{q with pipes := q.pipes.push id},
                by rw [modifyAttempt_get, ite_eq_left hact, hget]; rfl,
                rfl, Or.inl hopen, fun _ => rfl, fun hc hne => (hne hc).elim,
                fun c' n' hc' hw' hnr' hr' _ => (h57 c' n' hc' hw' hnr' hr').elim,
                fun _ c' n' hc' hw' hnr' hr' => h57 c' n' hc' hw' hnr' hr',
                fun hc c' hc' hw' hnr' => h62 c' hc' hw' hnr' i q hact hget hc,
                fun _ c' n' hc' hw' hnr' hr' => (h61 c' n' hc' hw' hnr' hr').elim,
                Or.inr ⟨hqchild, hlt, c, id, hcall, hwho, hnr, hcre, rfl⟩⟩
            · intro ht; rw [modifyAttempt_session]; exact ht
            · intro _ c' n' hc' hw' hnr' hr'; exact h57 c' n' hc' hw' hnr' hr'
          · exact stepTarget_invalid rfl
    · exact stepTarget_invalid rfl
  · -- 228
    rename_i hnr
    have h57 := no_res_of_nr hcall (by omega : c.nr ≠ 57)
    have h61 := no_res_of_nr hcall (by omega : c.nr ≠ 61)
    have h62 : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
        ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False :=
      fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hcall (by omega : c.nr ≠ 62) c' hc' hw' hnr'
    dsimp only [pure]
    split
    · split
      · exact stepTarget_invalid rfl
      · split
        · rename_i t _
          split
          · exact stepTarget_of_feed_ns hw trivial h57 h61 h62
          · refine ⟨fun _ => ?_⟩
            have hns : NonSent (if q.setupFailed = true then Input.prepareFailed t else Input.startTime t) := by
              split <;> exact trivial
            have hfl := LoopStay.feed_non_sent_step
              (ModifyAttempt a fun x => {x with t := some t, parentFailed := x.setupFailed}) _ hns
            have hmsz : (ModifyAttempt a fun x => {x with t := some t, parentFailed := x.setupFailed}).attempts.size = a.attempts.size := by
              rw [modifyAttempt_def]; split <;> simp
            have hmact : (ModifyAttempt a fun x => {x with t := some t, parentFailed := x.setupFailed}).active = a.active :=
              modifyAttempt_active _ _
            refine ⟨hfl.pos.trans (modifyAttempt_pos _ _), by have := hfl.size_le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j hne hlt
              have h1 := hfl.inactive_eq j (by rw [hmact]; exact hne) (by omega)
              rw [h1, modifyAttempt_get, ite_eq_right hne]
            · intro j hj
              rcases hfl.active_new j hj with h1 | h2
              · rw [hmact] at h1; exact Or.inl h1
              · exact Or.inr (by omega)
            · intro j q' hge' hq'
              obtain ⟨g1, g2, g3, _, g5⟩ := hfl.pushed j q' (by omega) hq'
              exact ⟨g1.trans (modifyAttempt_pos _ _), g2, g3, by simp [g5]⟩
            · intro j q' hj hq' _ hc hw q'' hq''
              have hmq : (ModifyAttempt a fun x => {x with t := some t, parentFailed := x.setupFailed}).attempts[j]? =
                  some {q' with t := some t, parentFailed := q'.setupFailed} := by
                rw [modifyAttempt_get, ite_eq_left hj, hq']; rfl
              obtain ⟨qb, hqb, _, _, g3, g4, _, _⟩ := hfl.active_kept j _ (by rw [hmact]; exact hj) hmq
              rw [hq''] at hqb; cases hqb; exact ⟨g3.trans hc, g4.trans hw⟩
            · intro j q' hj hq'
              rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'
              have hmq : (ModifyAttempt a fun x => {x with t := some t, parentFailed := x.setupFailed}).attempts[i]? =
                  some {q with t := some t, parentFailed := q.setupFailed} := by
                rw [modifyAttempt_get, ite_eq_left hact, hget]; rfl
              obtain ⟨qb, hqb, g1, g2, g3, _, _, g6⟩ := hfl.active_kept i _ (by rw [hmact]; exact hact) hmq
              refine ⟨qb, hqb, g1, Or.inl (g2.trans hopen), fun _ => g3,
                fun hc hne => (hne (g3.trans hc)).elim,
                fun c' n' hc' hw' hnr' hr' _ => (h57 c' n' hc' hw' hnr' hr').elim,
                fun _ c' n' hc' hw' hnr' hr' => h57 c' n' hc' hw' hnr' hr',
                fun hc c' hc' hw' hnr' => h62 c' hc' hw' hnr' i q hact hget hc,
                fun _ c' n' hc' hw' hnr' hr' => (h61 c' n' hc' hw' hnr' hr').elim,
                Or.inl g6⟩
            · intro ht'; exact hfl.term_mono (by rw [modifyAttempt_session]; exact ht')
            · intro _ c' n' hc' hw' hnr' hr'; exact h57 c' n' hc' hw' hnr' hr'
        · exact stepTarget_of_feed_ns hw trivial h57 h61 h62
    · exact stepTarget_invalid rfl
  · -- 57
    rename_i h57
    dsimp only [pure]
    split
    · rename_i keys idx killAt replyAt hph
      split
      · exact stepTarget_invalid rfl
      · rename_i hguard
        refine ⟨fun _ => ?_⟩
        have hchildNone : q.child = none := child_none_of hguard
        have hfl := LoopStay.feed_non_sent_step
          (ModifyAttempt a fun x => {x with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := decide (n < 0)})
          (.forkResult (decide (n > 0))) trivial
        have hmsz : (ModifyAttempt a fun x => {x with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := decide (n < 0)}).attempts.size = a.attempts.size := by
          rw [modifyAttempt_def]; split <;> simp
        have hmact : (ModifyAttempt a fun x => {x with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := decide (n < 0)}).active = a.active :=
          modifyAttempt_active _ _
        refine ⟨hfl.pos.trans (modifyAttempt_pos _ _), by have := hfl.size_le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hne hlt
          have h1 := hfl.inactive_eq j (by rw [hmact]; exact hne) (by omega)
          rw [h1, modifyAttempt_get, ite_eq_right hne]
        · intro j hj
          rcases hfl.active_new j hj with h1 | h2
          · rw [hmact] at h1; exact Or.inl h1
          · exact Or.inr (by omega)
        · intro j q' hge' hq'
          obtain ⟨g1, g2, g3, _, g5⟩ := hfl.pushed j q' (by omega) hq'
          exact ⟨g1.trans (modifyAttempt_pos _ _), g2, g3, by simp [g5]⟩
        · intro j q' hj hq' ht _ _ _ _
          rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'
          have : q.t.isNone = true := by simp [ht]
          exact (hguard (by simp [this])).elim
        · intro j q' hj hq'
          rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'
          have hmq : (ModifyAttempt a fun x => {x with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := decide (n < 0)}).attempts[i]? =
              some {q with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := decide (n < 0)} := by
            rw [modifyAttempt_get, ite_eq_left hact, hget]; rfl
          obtain ⟨qb, hqb, g1, g2, g3, _, _, g6⟩ := hfl.active_kept i _ (by rw [hmact]; exact hact) hmq
          refine ⟨qb, hqb, g1, Or.inl (g2.trans hopen), ?_, ?_, ?_, ?_, ?_, ?_, Or.inl g6⟩
          · intro hs; rw [hchildNone] at hs; cases hs
          · intro _ hne
            by_cases hpos : n > 0
            · exact ⟨c, n, hcall, hwho, h57, hres, hpos, by simpa [hpos] using g3⟩
            · simp [hpos] at g3; exact (hne g3).elim
          · intro c' n' hc' _ _ hr' hpos
            rw [hcall] at hc'; cases hc'; rw [hres] at hr'; cases hr'
            exact ⟨hchildNone, by simpa [hpos] using g3⟩
          · intro hs; rw [hchildNone] at hs; cases hs
          · intro _ c' hc' _ hnr62; rw [hcall] at hc'; cases hc'; omega
          · intro _ c' _ hc' _ hnr61 _; rw [hcall] at hc'; cases hc'; omega
        · intro ht; rw [hph] at ht; cases ht
        · intro ht; rw [hph] at ht; cases ht
    · exact stepTarget_invalid rfl
  · -- 230
    rename_i hnr
    have h57 := no_res_of_nr hcall (by omega : c.nr ≠ 57)
    have h61 := no_res_of_nr hcall (by omega : c.nr ≠ 61)
    have h62 : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
        ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False :=
      fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hcall (by omega : c.nr ≠ 62) c' hc' hw' hnr'
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact stepTarget_invalid rfl
      | exact stepTarget_of_quiet (QuietEvo.of_loopStay hw (LoopStay.refl a)) h57 h61 h62
      | (apply stepTarget_of_feed_ns hw trivial h57 h61 h62)
      | (apply stepTarget_of_feed_mod_ns hw trivial h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · -- 62
    rename_i hnr
    have h57 := no_res_of_nr hcall (by omega : c.nr ≠ 57)
    have h61 := no_res_of_nr hcall (by omega : c.nr ≠ 61)
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact stepTarget_invalid rfl
      | (have h62 : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
             ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False := by
           intro _ _ _ _ j q' hj hq' hc
           rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'
           have hcs := ‹q.child = some _›; rw [hc] at hcs; cases hcs
         first
           | (apply stepTarget_of_mod_sp hw h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
           | (apply stepTarget_of_feed_congr_mod_ns hw trivial h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  · -- 61
    rename_i h61
    have h57 := no_res_of_nr hcall (by omega : c.nr ≠ 57)
    have h62 : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
        ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False :=
      fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hcall (by omega : c.nr ≠ 62) c' hc' hw' hnr'
    dsimp only [pure]
    split
    · -- n < 0: feed (modifyAttempt a waitFailed) .waitError -> isTerminalPhase = true!
      refine ⟨fun _ => ?_⟩
      have hq := QuietEvo.of_loopStay hw (LoopStay.trans
        (LoopStay.modifyAttempt_step (f := fun x => {x with waitFailed := true})
          (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
        (LoopStay.feed_non_sent_step _ .waitError trivial))
      have hterm_out : isTerminalPhase (Feed (ModifyAttempt a fun x => {x with waitFailed := true}) .waitError).session.phase = true := by
        rw [feed_session]; exact isTerminalPhase_step_waitError _
      refine ⟨hq.pos, hq.size_le, hq.inactive_eq, hq.active_new, ?_, ?_, ?_, hq.term_mono, ?_⟩
      · intro j q' hge' hget'
        obtain ⟨g1, g2, g3, _, g5⟩ := hq.pushed j q' hge' hget'
        exact ⟨g1, g2, g3, by simp [g5]⟩
      · intro j q' hj hget' _ hc hw q'' hq''
        obtain ⟨qb, hqb, _, _, g3, g4, _, _⟩ := hq.active_kept j q' hj hget'
        rw [hq''] at hqb; cases hqb; exact ⟨g3.trans hc, g4.trans hw⟩
      · intro j q' hj hget'
        obtain ⟨qb, hqb, g1, g2, g3, _, _, g6⟩ := hq.active_kept j q' hj hget'
        refine ⟨qb, hqb, g1, g2, fun _ => g3,
          fun hc hne => (hne (g3.trans hc)).elim,
          fun c' n' hc' hw' hnr' hr' _ => (h57 c' n' hc' hw' hnr' hr').elim,
          fun _ c' n' hc' hw' hnr' hr' => h57 c' n' hc' hw' hnr' hr',
          fun hc c' hc' hw' hnr' => h62 c' hc' hw' hnr' j q' hj hget' hc,
          fun _ _ _ _ _ _ _ => hterm_out,
          Or.inl g6⟩
      · intro _ c' n' hc' hw' hnr' hr'; exact h57 c' n' hc' hw' hnr' hr'
    · split
      · rename_i tid hchild
        have h61' : ∀ c' n', e.call = some c' → c'.tid = pid1 → c'.nr = 61 → c'.result = some n' →
            ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False := by
          intro _ _ _ _ _ _ j q' hj hq' hc
          rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'; rw [hc] at hchild; cases hchild
        split
        · -- bad wait4 args: feed a .fatal
          refine ⟨fun _ => ?_⟩
          have hq := QuietEvo.of_loopStay hw (LoopStay.feed_non_sent_step a .fatal trivial)
          refine ⟨hq.pos, hq.size_le, hq.inactive_eq, hq.active_new, ?_, ?_, ?_, hq.term_mono, ?_⟩
          · intro j q' hge' hget'
            obtain ⟨g1, g2, g3, _, g5⟩ := hq.pushed j q' hge' hget'
            exact ⟨g1, g2, g3, by simp [g5]⟩
          · intro j q' hj hget' _ hc hw' q'' hq''
            obtain ⟨qb, hqb, _, _, g3, g4, _, _⟩ := hq.active_kept j q' hj hget'
            rw [hq''] at hqb; cases hqb; exact ⟨g3.trans hc, g4.trans hw'⟩
          · intro j q' hj hget'
            obtain ⟨qb, hqb, g1, g2, g3, _, _, g6⟩ := hq.active_kept j q' hj hget'
            refine ⟨qb, hqb, g1, g2, fun _ => g3,
              fun hc hne => (hne (g3.trans hc)).elim,
              fun c' n' hc' hw' hnr' hr' _ => (h57 c' n' hc' hw' hnr' hr').elim,
              fun _ c' n' hc' hw' hnr' hr' => h57 c' n' hc' hw' hnr' hr',
              fun hc c' hc' hw' hnr' => h62 c' hc' hw' hnr' j q' hj hget' hc,
              fun hc c' n' hc' hw' hnr' hr' => (h61' c' n' hc' hw' hnr' hr' j q' hj hget' hc).elim,
              Or.inl g6⟩
          · intro _ c' n' hc' hw' hnr' hr'; exact h57 c' n' hc' hw' hnr' hr'
        · split
          · -- waited := some ...
            rename_i st _
            refine ⟨fun _ => ?_⟩
            have hsz : (ModifyAttempt a fun x => {x with waited := some (UInt32.ofNat (little st))}).attempts.size = a.attempts.size := by
              rw [modifyAttempt_def]; split <;> simp
            refine ⟨modifyAttempt_pos a _, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j hne _; rw [modifyAttempt_get, ite_eq_right hne]
            · intro j hj; rw [modifyAttempt_active] at hj; exact Or.inl hj
            · intro j q' hge' hq'; have := (Array.getElem?_eq_some_iff.mp hq').1; omega
            · intro j q' hj hq' _ hc _ _ _
              rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'; rw [hc] at hchild; cases hchild
            · intro j q' hj hq'
              rw [hact] at hj; cases hj; rw [hget] at hq'; cases hq'
              refine ⟨{q with waited := some (UInt32.ofNat (little st))},
                by rw [modifyAttempt_get, ite_eq_left hact, hget]; rfl,
                rfl, Or.inl hopen, fun _ => rfl, fun hc hne => (hne hc).elim,
                fun c' n' hc' hw' hnr' hr' _ => (h57 c' n' hc' hw' hnr' hr').elim,
                fun _ c' n' hc' hw' hnr' hr' => h57 c' n' hc' hw' hnr' hr',
                fun hc c' hc' hw' hnr' => h62 c' hc' hw' hnr' i q hact hget hc,
                fun hc c' n' hc' hw' hnr' hr' => (h61' c' n' hc' hw' hnr' hr' i q hact hget hc).elim,
                Or.inl rfl⟩
            · intro ht; rw [modifyAttempt_session]; exact ht
            · intro _ c' n' hc' hw' hnr' hr'; exact h57 c' n' hc' hw' hnr' hr'
          · exact stepTarget_invalid rfl
      · exact stepTarget_invalid rfl
  · -- 0
    rename_i hnr
    have h57 := no_res_of_nr hcall (by omega : c.nr ≠ 57)
    have h61 := no_res_of_nr hcall (by omega : c.nr ≠ 61)
    have h62 : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
        ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False :=
      fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hcall (by omega : c.nr ≠ 62) c' hc' hw' hnr'
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact stepTarget_invalid rfl
      | exact stepTarget_of_quiet (QuietEvo.of_loopStay hw (LoopStay.refl a)) h57 h61 h62
      | (apply stepTarget_of_feed_ns hw trivial h57 h61 h62)
      | (apply stepTarget_of_mod_sp hw h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | (apply stepTarget_of_feed_mod_ns hw trivial h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · -- 1
    rename_i hnr
    have h57 := no_res_of_nr hcall (by omega : c.nr ≠ 57)
    have h61 := no_res_of_nr hcall (by omega : c.nr ≠ 61)
    have h62 : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
        ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False :=
      fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hcall (by omega : c.nr ≠ 62) c' hc' hw' hnr'
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact stepTarget_invalid rfl
      | exact stepTarget_of_quiet (QuietEvo.of_loopStay hw (LoopStay.refl a)) h57 h61 h62
      | (apply stepTarget_of_mod_sp hw h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | (apply stepTarget_of_feed_mod_ns hw trivial h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | (with_reducible apply stepTarget_of_jp; assumption)
  · -- 3
    rename_i hnr
    have h57 := no_res_of_nr hcall (by omega : c.nr ≠ 57)
    have h61 := no_res_of_nr hcall (by omega : c.nr ≠ 61)
    have h62 : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
        ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False :=
      fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hcall (by omega : c.nr ≠ 62) c' hc' hw' hnr'
    repeat' (first | mon_have_step | mon_ite_step | mon_pure_step | (intro) | (split))
    all_goals first
      | with_reducible exact stepTarget_invalid rfl
      | exact stepTarget_of_quiet (QuietEvo.of_loopStay hw (LoopStay.refl a)) h57 h61 h62
      | (apply stepTarget_of_mod_sp hw h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | (apply stepTarget_of_feed_mod_ns hw trivial h57 h61 h62; intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | (with_reducible apply stepTarget_of_jp; assumption)
  · -- other
    rename_i _ _ h57 _ _ h61 _ _ _
    mon_pure_step
    have h57' := no_res_of_nr hcall h57
    have h61' := no_res_of_nr hcall h61
    have h62' : ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr = 62 →
        ∀ j q', a.active = some j → a.attempts[j]? = some q' → q'.child = none → False := by
      intro c' hc' _ hnr62 _ _ _ _ _
      rw [hcall] at hc'; cases hc'
      have : c.nr ≠ 62 := by assumption
      exact this hnr62
    exact stepTarget_of_quiet (QuietEvo.of_loopStay hw (LoopStay.refl a)) h57' h61' h62'

/-- Composes a `LoopStay a b` prefix with `StepEvo e b c` to produce `StepEvo e a c`. -/
private theorem stepEvo_of_loopStay_step {e : Edge} {a b c : Monitor}
    (hab : LoopStay a b) (hbc : StepEvo e b c) : StepEvo e a c := by
  refine ⟨hbc.pos.trans hab.pos, Nat.le_trans hab.size_le hbc.size_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hne hlt
    have hbne : b.active ≠ some j := fun h => by
      rcases hab.active_new j h with h1 | h2
      · exact hne h1
      · omega
    exact (hbc.inactive_eq j hbne (Nat.lt_of_lt_of_le hlt hab.size_le)).trans (hab.inactive_eq j hne hlt)
  · intro j hj
    rcases hbc.active_new j hj with h1 | h2
    · exact hab.active_new j h1
    · exact Or.inr (Nat.le_trans hab.size_le h2)
  · intro j q hge hq
    by_cases hlt : j < b.attempts.size
    · cases hbq : b.attempts[j]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hbq) (by omega)
      | some qb =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := hab.pushed j qb hge hbq
        by_cases hba : b.active = some j
        · obtain ⟨qc, hqc, g1, _, _, _, _, _, _, _, gp⟩ := hbc.active_evo j qb hba hbq
          rw [hq] at hqc; cases hqc
          obtain ⟨hch, hwa⟩ := hbc.fresh_stay j qb hba hbq h4 h2 h3 q hq
          have hpsz : q.pipes.size ≤ 1 := by
            rcases gp with heq | ⟨_, _, _, _, _, _, _, _, hpush⟩
            · rw [heq, h5]; simp
            · rw [hpush, Array.size_push, h5]; simp
          exact ⟨g1.trans h1, hch, hwa, hpsz⟩
        · have heq := hbc.inactive_eq j hba hlt
          rw [hq, hbq] at heq; cases heq
          exact ⟨h1, h2, h3, by simp [h5]⟩
    · have ⟨g1, g2, g3, g4⟩ := hbc.pushed j q (by omega) hq
      exact ⟨g1.trans hab.pos, g2, g3, g4⟩
  · intro i q hi hq ht hc hw q' hq'
    obtain ⟨qb, hqb, _, _, h3, h4, h5, _⟩ := hab.active_kept i q hi hq
    exact hbc.fresh_stay i qb (hab.active_stays i hi) hqb (h5.trans ht) (h3.trans hc) (h4.trans hw) q' hq'
  · intro i q hi hq
    obtain ⟨qb, hqb, h1, _, h3, _, _, h6⟩ := hab.active_kept i q hi hq
    obtain ⟨qc, hqc, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hbc.active_evo i qb (hab.active_stays i hi) hqb
    refine ⟨qc, hqc, g1.trans h1, g2.elim Or.inl (fun hf => Or.inr (hf.trans (congrArg some hab.pos))),
      fun hs => (g3 (by rw [h3]; exact hs)).trans h3,
      fun hc => g4 (h3.trans hc),
      fun c' n' hc' hw' hnr' hr' hpos => by
        obtain ⟨hbc', hqc'⟩ := g5 c' n' hc' hw' hnr' hr' hpos
        exact ⟨h3.symm.trans hbc', hqc'⟩,
      fun hs => g6 (by rw [h3]; exact hs),
      fun hc => g7 (h3.trans hc),
      fun hc => g8 (h3.trans hc),
      g9.elim (fun heq => Or.inl (heq.trans h6)) (fun ⟨hbc', hlt, rest⟩ =>
        Or.inr ⟨h3.symm.trans hbc', by rw [← h6]; exact hlt, by rw [← h6]; exact rest⟩)⟩
  · intro ht; exact hbc.term_mono (hab.term_mono ht)
  · intro ht; exact hbc.term_no_fork (hab.term_mono ht)

private def StepStay (p : Nat) (a b : Monitor) : Prop :=
  WinState p b ∧ LoopStay a b

private theorem StepStay.acceptBytes {p : Nat} {a b : Monitor} (hb : StepStay p a b) (bs : ByteArray) :
    StepStay p a (Spec.Gate.acceptBytes b bs) :=
  ⟨hb.1.acceptBytes bs, hb.2.trans (LoopStay.acceptBytes_step b bs)⟩

private theorem StepStay.feed_nsm {p : Nat} {a b : Monitor} (hb : StepStay p a b) (raw : ByteArray) :
    StepStay p a (Feed b (.nsm raw)) :=
  ⟨hb.1.feed_nsm raw, hb.2.trans (LoopStay.feed_non_sent_step b (.nsm raw) trivial)⟩

private theorem stepTarget_of_stay_none {p : Nat} {e : Edge} {a b : Monitor}
    (hb : StepStay p a b) (hc : ∀ c, e.call = some c → False) : StepTarget e a b :=
  ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.refl b))
      (fun c _ h => (hc c h).elim) (fun c _ h => (hc c h).elim) (fun c h _ _ _ _ _ _ _ => (hc c h).elim))⟩

private theorem stepTarget_of_stay_child {p : Nat} {e : Edge} {a b : Monitor} {c : Call}
    (hb : StepStay p a b) (hc : e.call = some c) (hne : (c.tid != pid1) = true) :
    StepTarget e a b := by
  have hne' : c.tid ≠ pid1 := by simpa using hne
  refine ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.refl b))
      (fun c' _ h hw _ _ => by rw [hc] at h; cases h; exact hne' hw)
      (fun c' _ h hw _ _ => by rw [hc] at h; cases h; exact hne' hw)
      (fun c' h hw _ _ _ _ _ _ => by rw [hc] at h; cases h; exact hne' hw))⟩

private theorem stepTarget_of_stay_child_valid {p : Nat} {e : Edge} {a b : Monitor} {c : Call}
    (hb : StepStay p a b) (hc : e.call = some c) (hne : (c.tid != pid1) = true) (v : Bool) :
    StepTarget e a {b with valid := v} := by
  have hne' : c.tid ≠ pid1 := by simpa using hne
  have hq : QuietEvo b {b with valid := v} :=
    (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.refl b)).congr_right rfl rfl rfl rfl
  refine ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet hq
      (fun c' _ h hw _ _ => by rw [hc] at h; cases h; exact hne' hw)
      (fun c' _ h hw _ _ => by rw [hc] at h; cases h; exact hne' hw)
      (fun c' h hw _ _ _ _ _ _ => by rw [hc] at h; cases h; exact hne' hw))⟩

private theorem stepTarget_of_stay_noRes {p : Nat} {e : Edge} {a b : Monitor} {c : Call}
    (hb : StepStay p a b) (hc : e.call = some c) (hr : ∀ k, c.result = some k → False)
    (hk62 : ¬(c.nr == 62 && !Option.any (fun q => q.kill.isNone && q.waited.isNone && !q.waitFailed &&
      (q.killSleep || q.cleanupNeeded) && c.args.arg2 == 9 &&
      Option.any (fun t => c.args.arg1 == BitVec.ofNat 64 t.val &&
        Option.any (fun p => p.parentThread == some pid1) (e.before.external.process? t.toProcessId)) q.child)
      (b.active.bind (b.attempts[·]?))) = true) :
    StepTarget e a b := by
  refine ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.refl b))
      (fun c' n' h _ _ hres => by rw [hc] at h; cases h; exact hr n' hres)
      (fun c' n' h _ _ hres => by rw [hc] at h; cases h; exact hr n' hres)
      (fun c' h _ hnr i q hi hget hch => by
        rw [hc] at h; cases h
        exact hk62 (by simp [hnr, hi, hget, hch])))⟩

private theorem stepTarget_of_stay_req {p : Nat} {e : Edge} {a b : Monitor} {q : Attempt}
    {c : Call} {n : Int} {i : Nat} (hb : StepStay p a b)
    (hact : b.active = some i) (hget : b.attempts[i]? = some q)
    (hcall : e.call = some c) (hwho : ¬(c.tid != pid1) = true) (hres : c.result = some n) :
    StepTarget e a (RequestStep b q e c n) :=
  ⟨fun hv => stepEvo_of_loopStay_step hb.2
    ((stepEvo_requestStep hb.1.1 hb.1.2.1 hact hget hcall (by simpa using hwho) hres).ok hv)⟩

private theorem stepTarget_of_stay_fileStep {p : Nat} {e : Edge} {a b : Monitor} {c : Call} {n : Int}
    (hb : StepStay p a b) (hc : e.call = some c)
    (hnone : b.active.bind (b.attempts[·]?) = none)
    (hg : ¬((c.nr == 57 || c.nr == 293 || c.nr == 61 || c.nr == 62) && (b.active.bind (b.attempts[·]?)).isNone) = true) :
    StepTarget e a (FileStep b e c n) := by
  have h57 : c.nr ≠ 57 := fun h => hg (by simp [h, hnone])
  have h61 : c.nr ≠ 61 := fun h => hg (by simp [h, hnone])
  have h62 : c.nr ≠ 62 := fun h => hg (by simp [h, hnone])
  exact ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet (QuietEvo.fileStep_step hb.1.2.1 e c n)
      (no_res_of_nr hc h57) (no_res_of_nr hc h61)
      (fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hc h62 c' hc' hw' hnr'))⟩

private theorem stepTarget_of_jp_none {e : Edge} {a b : Monitor}
    {J : PUnit → Id Monitor} {r : PUnit}
    (hJ : b.active.bind (b.attempts[·]?) = none → ∀ r, StepTarget e a (J r))
    (hact : ∀ i, b.active = some i → False) : StepTarget e a (J r) := by
  have hnone : b.active = none := by
    cases h : b.active with
    | none => rfl
    | some i => exact (hact i h).elim
  exact hJ (by simp [hnone]) r

private theorem stepTarget_of_jp_oob {e : Edge} {a b : Monitor}
    {J : PUnit → Id Monitor} {r : PUnit} {i : Nat}
    (hJ : b.active.bind (b.attempts[·]?) = none → ∀ r, StepTarget e a (J r))
    (hact : b.active = some i) (hget : ∀ q, b.attempts[i]? = some q → False) :
    StepTarget e a (J r) := by
  have hnone : b.attempts[i]? = none := by
    cases h : b.attempts[i]? with
    | none => rfl
    | some q => exact (hget q h).elim
  exact hJ (by simp [hact, hnone]) r

private theorem stepTarget_of_stay_other_feed_ns {p : Nat} {e : Edge} {a b : Monitor}
    {c : Call} {inp : Input} (hb : StepStay p a b) (hc : e.call = some c)
    (h57 : c.nr ≠ 57) (h61 : c.nr ≠ 61) (h62 : c.nr ≠ 62) (hns : NonSent inp) :
    StepTarget e a (Feed b inp) :=
  ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.feed_non_sent_step b inp hns))
      (no_res_of_nr hc h57) (no_res_of_nr hc h61)
      (fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hc h62 c' hc' hw' hnr'))⟩

private theorem stepTarget_of_stay_trunc1 {p : Nat} {e : Edge} {a b : Monitor}
    {c : Call} {ta : Bool} {rr : Nat} {v : Bool} {inp : Input}
    (hb : StepStay p a b) (hc : e.call = some c)
    (hnr : (c.nr == 2 && c.args.arg2 == 0x80201) = true) (hns : NonSent inp) :
    StepTarget e a (Feed {b with truncateAttempted := ta, retryRemaining := rr, valid := v} inp) := by
  have h2 : c.nr = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hnr).1
  have h1 : LoopStay b {b with truncateAttempted := ta, retryRemaining := rr, valid := v} :=
    (LoopStay.refl b).congr_right rfl rfl rfl rfl
  have hq : QuietEvo b (Feed {b with truncateAttempted := ta, retryRemaining := rr, valid := v} inp) :=
    QuietEvo.of_loopStay hb.1.2.1 (h1.trans (LoopStay.feed_non_sent_step _ inp hns))
  exact ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet hq (no_res_of_nr hc (by omega)) (no_res_of_nr hc (by omega))
      (fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hc (by omega) c' hc' hw' hnr'))⟩

private theorem stepTarget_of_stay_trunc2 {p : Nat} {e : Edge} {a b : Monitor}
    {c : Call} {ta : Bool} {rr : Nat} {v : Bool} {inp1 inp2 : Input}
    (hb : StepStay p a b) (hc : e.call = some c)
    (hnr : (c.nr == 2 && c.args.arg2 == 0x80201) = true)
    (hns1 : NonSent inp1) (hns2 : NonSent inp2) :
    StepTarget e a (Feed {(Feed b inp1) with truncateAttempted := ta, retryRemaining := rr, valid := v} inp2) := by
  have h2 : c.nr = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hnr).1
  have h1 : LoopStay b {(Feed b inp1) with truncateAttempted := ta, retryRemaining := rr, valid := v} :=
    (LoopStay.feed_non_sent_step b inp1 hns1).congr_right rfl rfl rfl rfl
  have hq : QuietEvo b (Feed {(Feed b inp1) with truncateAttempted := ta, retryRemaining := rr, valid := v} inp2) :=
    QuietEvo.of_loopStay hb.1.2.1 (h1.trans (LoopStay.feed_non_sent_step _ inp2 hns2))
  exact ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet hq (no_res_of_nr hc (by omega)) (no_res_of_nr hc (by omega))
      (fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hc (by omega) c' hc' hw' hnr'))⟩

private theorem stepTarget_of_stay_sent {p : Nat} {e : Edge} {a b : Monitor}
    {c : Call} {v : Bool} {complete : Bool} (hb : StepStay p a b) (hc : e.call = some c)
    (hnr : (c.nr == 1) = true) :
    StepTarget e a (Feed {b with valid := v} (.sent complete)) := by
  have h1 : c.nr = 1 := beq_iff_eq.mp hnr
  have hq1 : QuietEvo b {b with valid := v} :=
    (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.refl b)).congr_right rfl rfl rfl rfl
  have hw' : WindowInv p {b with valid := v} := hb.1.2.1.congr rfl rfl rfl
  have hm' : MInv {b with valid := v} := hb.1.1.congr rfl rfl rfl
  have hsq' : Send82Quiet {b with valid := v} := hb.1.2.2
  have hq2 : QuietEvo {b with valid := v} (Feed {b with valid := v} (.sent complete)) :=
    QuietEvo.feed_sent_step hw' hm' hsq' complete
  exact ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet (hq1.trans hq2) (no_res_of_nr hc (by omega)) (no_res_of_nr hc (by omega))
      (fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hc (by omega) c' hc' hw' hnr'))⟩

private theorem stepTarget_of_stay_retry_self {p : Nat} {e : Edge} {a b : Monitor}
    {c : Call} {rr : Nat} (hb : StepStay p a b) (hc : e.call = some c) (hnr : (c.nr == 230) = true) :
    StepTarget e a {b with retryRemaining := rr} := by
  have h230 : c.nr = 230 := beq_iff_eq.mp hnr
  have hq : QuietEvo b {b with retryRemaining := rr} :=
    (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.refl b)).congr_right rfl rfl rfl rfl
  exact ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet hq (no_res_of_nr hc (by omega)) (no_res_of_nr hc (by omega))
      (fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hc (by omega) c' hc' hw' hnr'))⟩

private theorem stepTarget_of_stay_retry_valid {p : Nat} {e : Edge} {a b : Monitor}
    {c : Call} {rr : Nat} {v : Bool} (hb : StepStay p a b) (hc : e.call = some c)
    (hnr : (c.nr == 230) = true) :
    StepTarget e a {b with retryRemaining := rr, valid := v} := by
  have h230 : c.nr = 230 := beq_iff_eq.mp hnr
  have hq : QuietEvo b {b with retryRemaining := rr, valid := v} :=
    (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.refl b)).congr_right rfl rfl rfl rfl
  exact ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet hq (no_res_of_nr hc (by omega)) (no_res_of_nr hc (by omega))
      (fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hc (by omega) c' hc' hw' hnr'))⟩

private theorem stepTarget_of_stay_eintr {p : Nat} {e : Edge} {a b : Monitor}
    {c : Call} (hb : StepStay p a b) (hc : e.call = some c) (hnr : (c.nr == 0) = true) :
    StepTarget e a b := by
  have h0 : c.nr = 0 := beq_iff_eq.mp hnr
  exact ⟨fun _ => stepEvo_of_loopStay_step hb.2
    (stepEvo_of_quiet (QuietEvo.of_loopStay hb.1.2.1 (LoopStay.refl b))
      (no_res_of_nr hc (by omega)) (no_res_of_nr hc (by omega))
      (fun c' hc' hw' hnr' _ _ _ _ _ => no_call_of_nr hc (by omega) c' hc' hw' hnr'))⟩

private theorem nr_ne_of_beq' {c : Call} {k m : Nat} (h : (c.nr == k) = true) (hne : k ≠ m) :
    c.nr ≠ m := by
  have hk : c.nr = k := beq_iff_eq.mp h; omega

set_option maxHeartbeats 400000 in
theorem stepEvo_observe {p : Nat} {m : Model} {a : Monitor} {e : Edge}
    (hm : MInv a) (hw : WindowInv p a) (hsq : Send82Quiet a)
    (hv : (observe m a e).valid = true) :
    StepEvo e a (observe m a e) := by
  suffices hmain : StepTarget e a (observe m a e) from hmain.ok hv
  unfold Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine forIn_change (P := StepStay p a) (Q := StepTarget e a) _ _ _ _
    ⟨⟨hm, hw, hsq⟩, LoopStay.refl a⟩ ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact ⟨⟨hb.1.1.congr rfl rfl rfl, hb.1.2.1.congr rfl rfl rfl, hb.1.2.2⟩,
          hb.2.congr_right rfl rfl rfl rfl⟩
      | exact hb.acceptBytes _
  · intro b hb
    inv_have_step
    split
    change_jp1_step (StepStay p a)
    · intro r b hb
      refine forIn_change (P := StepStay p a) (Q := StepTarget e a) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'; exact hb'.feed_nsm raw
      · intro b hb
        repeat' (first | obs_have_step b | mon_ite_step | mon_pure_step | (intro) | (split))
        all_goals first
          | exact stepTarget_invalid rfl
          | (apply stepTarget_of_stay_none hb; assumption; done)
          | (apply stepTarget_of_stay_child hb <;> assumption; done)
          | (apply stepTarget_of_stay_child_valid hb <;> assumption; done)
          | (apply stepTarget_of_stay_noRes hb <;> assumption; done)
          | (apply stepTarget_of_stay_req hb <;> assumption; done)
          | (apply stepTarget_of_stay_fileStep hb <;> assumption; done)
          | (apply stepTarget_of_jp_none <;> assumption; done)
          | (apply stepTarget_of_jp_oob <;> assumption; done)
          | (apply stepTarget_of_stay_trunc1 hb <;> first | assumption | exact trivial; done)
          | (apply stepTarget_of_stay_trunc2 hb <;> first | assumption | exact trivial; done)
          | (apply stepTarget_of_stay_sent hb <;> assumption; done)
          | (apply stepTarget_of_stay_retry_self hb <;> assumption; done)
          | (apply stepTarget_of_stay_retry_valid hb <;> assumption; done)
          | (apply stepTarget_of_stay_eintr hb <;> assumption; done)
          | (apply stepTarget_of_stay_other_feed_ns hb <;>
               first | assumption | exact trivial | (apply nr_ne_of_beq' (by assumption); decide); done)
          | (with_reducible apply stepTarget_of_jp; assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ ⟨⟨hb.1.1.congr rfl rfl rfl, hb.1.2.1.congr rfl rfl rfl, hb.1.2.2⟩,
          hb.2.congr_right rfl rfl rfl rfl⟩
      · exact hJ _ _ hb

/-! ## Part 3: Attempt-window theorems on traces -/

private theorem monAt_take_succ (m : Model) (es : List Edge) {k : Nat} {e : Edge}
    (hk : es[k]? = some e) :
    monAt m (es.take (k + 1)) =
      {(observe m (monAt m (es.take k)) e) with pos := (monAt m (es.take k)).pos + 1} := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hk
  have htake : es.take (k + 1) = es.take k ++ [e] := by
    rw [List.take_succ_eq_append_getElem hlt, heq]
  rw [htake]
  simp [monAt, monitor, List.foldl_append]

private theorem monAt_valid_take {m : Model} {es : List Edge}
    (hv : (monAt m es).valid = true) (k : Nat) :
    (monAt m (es.take k)).valid = true :=
  monAt_valid_prefix m (es.take k) (es.drop k) (by simpa [List.take_append_drop] using hv)

private theorem stepEvo_at (m : Model) (es : List Edge)
    (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {k : Nat} {e : Edge} (hk : es[k]? = some e) :
    StepEvo e (monAt m (es.take k)) (observe m (monAt m (es.take k)) e) := by
  have hlt : k < es.length := (List.getElem?_eq_some_iff.mp hk).1
  have hsw := strictWindowInv_monAt m (es.take k) (fun j hj => by
    have hj' : j < k := by rw [List.length_take] at hj; omega
    have htake : (es.take k).take j = es.take j := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htake]; exact hsq j (by omega))
  have hv1 : (monAt m (es.take (k + 1))).valid = true := monAt_valid_take hv (k + 1)
  rw [monAt_take_succ m es hk] at hv1
  exact stepEvo_observe (minv_monAt m (es.take k)) hsw.win (hsq k hlt) hv1

/-- Once an attempt `i` exists at `k` with `finishAt = some f`, it is frozen forever after. -/
private theorem attempt_frozen_of_finished (m : Model) (es : List Edge)
    (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {i k : Nat} {q : Attempt} (hk : k ≤ es.length)
    (hget : (monAt m (es.take k)).attempts[i]? = some q) (hfin : q.finishAt ≠ none) :
    ∀ k', k ≤ k' → k' ≤ es.length → (monAt m (es.take k')).attempts[i]? = some q := by
  intro k' hle hle'
  induction k' with
  | zero =>
    have : k = 0 := by omega
    subst this; exact hget
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have hprev := ih hkn (by omega)
      cases hget_e : es[n]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hget_e) (by omega)
      | some e =>
        have hstep := stepEvo_at m es hv hsq hget_e
        have hsw := strictWindowInv_monAt m (es.take n) (fun j hj => by
          have hj' : j < n := by rw [List.length_take] at hj; omega
          rw [List.take_take, Nat.min_eq_left (by omega)]; exact hsq j (by omega))
        have hne : (monAt m (es.take n)).active ≠ some i := fun hact =>
          hfin ((hsw.win.open_iff i q hprev).mpr hact)
        have hlt_sz : i < (monAt m (es.take n)).attempts.size :=
          (Array.getElem?_eq_some_iff.mp hprev).1
        rw [monAt_take_succ m es hget_e]
        change (observe m (monAt m (es.take n)) e).attempts[i]? = some q
        exact (hstep.inactive_eq i hne hlt_sz).trans hprev
    · have : k = n + 1 := by omega
      subst this; exact hget

/-- Monotonicity of attempt existence and preservation of `beginAt`. -/
private theorem attempt_persists (m : Model) (es : List Edge)
    (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {i k : Nat} {qk : Attempt} (hk : k ≤ es.length)
    (hget : (monAt m (es.take k)).attempts[i]? = some qk) :
    ∀ k', k ≤ k' → k' ≤ es.length →
      ∃ q', (monAt m (es.take k')).attempts[i]? = some q' ∧ q'.beginAt = qk.beginAt := by
  intro k' hle hle'
  induction k' with
  | zero =>
    have : k = 0 := by omega
    subst this; exact ⟨qk, hget, rfl⟩
  | succ n ih =>
    by_cases hkn : k ≤ n
    · obtain ⟨qn, hqn, hbn⟩ := ih hkn (by omega)
      cases hget_e : es[n]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hget_e) (by omega)
      | some e =>
        have hstep := stepEvo_at m es hv hsq hget_e
        rw [monAt_take_succ m es hget_e]
        by_cases hact : (monAt m (es.take n)).active = some i
        · obtain ⟨qn', hqn', hbn', _⟩ := hstep.active_evo i qn hact hqn
          exact ⟨qn', hqn', hbn'.trans hbn⟩
        · have hlt_sz : i < (monAt m (es.take n)).attempts.size :=
            (Array.getElem?_eq_some_iff.mp hqn).1
          exact ⟨qn, (hstep.inactive_eq i hact hlt_sz).trans hqn, hbn⟩
    · have : k = n + 1 := by omega
      subst this; exact ⟨qk, hget, rfl⟩

/-- Every attempt recorded at the end of `es` is born at edge `q.beginAt`, starts with
    `child = none`, `waited = none`, `pipes.size ≤ 1`, and stays active at every edge `k`
    with `q.beginAt + 1 ≤ k ≤ q.finishAt.getD es.length` (when `k < es.length`, or whenever `k ≤ f`
    for `finishAt = some f`). -/
theorem attempt_birth_and_active (m : Model) (es : List Edge)
    (hv : (monAt m es).valid = true)
    (hsq : ∀ k < es.length, Send82Quiet (monAt m (es.take k)))
    {i : Nat} {q : Attempt} (hidx : (monAt m es).attempts[i]? = some q) :
    q.beginAt < es.length ∧
    (∀ f, q.finishAt = some f → q.beginAt ≤ f ∧ f < es.length) ∧
    (∃ q0, (monAt m (es.take (q.beginAt + 1))).attempts[i]? = some q0 ∧
      q0.beginAt = q.beginAt ∧ q0.child = none ∧ q0.waited = none ∧ q0.pipes.size ≤ 1) ∧
    (∀ k, q.beginAt + 1 ≤ k → k ≤ es.length → (∀ f, q.finishAt = some f → k ≤ f) →
      (monAt m (es.take k)).active = some i ∧
      ∃ qk, (monAt m (es.take k)).attempts[i]? = some qk ∧ qk.finishAt = none) := by
  have hsw_end := strictWindowInv_monAt m es hsq
  have hlt_b : q.beginAt < es.length := (hsw_end.lt i q hidx).1
  have hfin_b : ∀ f, q.finishAt = some f → q.beginAt ≤ f ∧ f < es.length := fun f hf =>
    ⟨((hsw_end.win.bounds i q hidx).2 f hf).1, (hsw_end.lt i q hidx).2 f hf⟩
  -- At `k = q.beginAt`, attempt `i` does not yet exist (otherwise `beginAt < q.beginAt`).
  have habsent_before : (monAt m (es.take q.beginAt)).attempts.size ≤ i := by
    exact Classical.byContradiction fun hlt => by
      have hlt' : i < (monAt m (es.take q.beginAt)).attempts.size := by omega
      cases hget : (monAt m (es.take q.beginAt)).attempts[i]? with
      | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (by omega)
      | some qb =>
        have hsw_b := strictWindowInv_monAt m (es.take q.beginAt) (fun j hj => by
          have hj' : j < q.beginAt := by rw [List.length_take] at hj; omega
          rw [List.take_take, Nat.min_eq_left (by omega)]; exact hsq j (by omega))
        have hlt_qb : qb.beginAt < (es.take q.beginAt).length := (hsw_b.lt i qb hget).1
        rw [List.length_take, Nat.min_eq_left (by omega)] at hlt_qb
        obtain ⟨qend, hqend, hbe⟩ := attempt_persists m es hv hsq (by omega) hget es.length (by omega) (Nat.le_refl _)
        rw [List.take_length] at hqend
        rw [hidx] at hqend; cases hqend; omega
  -- At `k = q.beginAt + 1`, attempt `i` MUST exist (otherwise any later push has `beginAt > q.beginAt`).
  have hexists_after : ∃ q0, (monAt m (es.take (q.beginAt + 1))).attempts[i]? = some q0 := by
    exact Classical.byContradiction fun hnone => by
      have hsz : (monAt m (es.take (q.beginAt + 1))).attempts.size ≤ i :=
        Classical.byContradiction fun hlt => by
          cases hget : (monAt m (es.take (q.beginAt + 1))).attempts[i]? with
          | none => exact absurd (Array.getElem?_eq_none_iff.mp hget) (by omega)
          | some q0 => exact hnone ⟨q0, hget⟩
      have hgt : ∀ k, q.beginAt + 1 ≤ k → k ≤ es.length →
          ∀ qk, (monAt m (es.take k)).attempts[i]? = some qk → q.beginAt + 1 ≤ qk.beginAt := by
        intro k hk hle
        induction k with
        | zero => omega
        | succ n ih =>
          intro qk hqk
          by_cases h1 : q.beginAt + 1 ≤ n
          · cases hget_e : es[n]? with
            | none => exact absurd (List.getElem?_eq_none_iff.mp hget_e) (by omega)
            | some e =>
              have hstep := stepEvo_at m es hv hsq hget_e
              rw [monAt_take_succ m es hget_e] at hqk
              change (observe m (monAt m (es.take n)) e).attempts[i]? = some qk at hqk
              by_cases hin : i < (monAt m (es.take n)).attempts.size
              · cases hqn : (monAt m (es.take n)).attempts[i]? with
                | none => exact absurd (Array.getElem?_eq_none_iff.mp hqn) (by omega)
                | some qn =>
                  have hbn := ih h1 (by omega) qn hqn
                  by_cases hact : (monAt m (es.take n)).active = some i
                  · obtain ⟨qn', hqn', hbeq, _⟩ := hstep.active_evo i qn hact hqn
                    rw [hqk] at hqn'; cases hqn'; omega
                  · have heq := hstep.inactive_eq i hact hin
                    rw [hqk, hqn] at heq; cases heq; exact hbn
              · obtain ⟨hbeq, _⟩ := hstep.pushed i qk (by omega) hqk
                have hsw_n := strictWindowInv_monAt m (es.take n) (fun j hj => by
                  have hj' : j < n := by rw [List.length_take] at hj; omega
                  rw [List.take_take, Nat.min_eq_left (by omega)]; exact hsq j (by omega))
                have hpos_n : (monAt m (es.take n)).pos = n := by
                  rw [hsw_n.win.pos_eq, List.length_take, Nat.min_eq_left (by omega)]
                omega
          · have : n + 1 = q.beginAt + 1 := by omega
            rw [this] at hqk
            exact absurd (Array.getElem?_eq_some_iff.mp hqk).1 (by omega)
      have := hgt es.length (by omega) (Nat.le_refl _) q (by simpa [List.take_length] using hidx)
      omega
  obtain ⟨q0, hq0⟩ := hexists_after
  -- Since `i ≥ size` at `q.beginAt` and `attempts[i]? = some q0` at `q.beginAt + 1`, `pushed` applies!
  have hbirth : q0.beginAt = q.beginAt ∧ q0.child = none ∧ q0.waited = none ∧ q0.pipes.size ≤ 1 := by
    cases hget_e : es[q.beginAt]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hget_e) (by omega)
    | some e =>
      have hstep := stepEvo_at m es hv hsq hget_e
      rw [monAt_take_succ m es hget_e] at hq0
      change (observe m (monAt m (es.take q.beginAt)) e).attempts[i]? = some q0 at hq0
      obtain ⟨hb, hc, hw, hp⟩ := hstep.pushed i q0 habsent_before hq0
      have hsw_b := strictWindowInv_monAt m (es.take q.beginAt) (fun j hj => by
        have hj' : j < q.beginAt := by rw [List.length_take] at hj; omega
        rw [List.take_take, Nat.min_eq_left (by omega)]; exact hsq j (by omega))
      have hpos_b : (monAt m (es.take q.beginAt)).pos = q.beginAt := by
        rw [hsw_b.win.pos_eq, List.length_take, Nat.min_eq_left (by omega)]
      exact ⟨hb.trans hpos_b, hc, hw, hp⟩
  refine ⟨hlt_b, hfin_b, ⟨q0, hq0, hbirth⟩, ?_⟩
  intro k hk hle hfin_k
  obtain ⟨qk, hqk, _⟩ := attempt_persists m es hv hsq (by omega) hq0 k hk hle
  have hsw_k := strictWindowInv_monAt m (es.take k) (fun j hj => by
    have hj' : j < k := by rw [List.length_take] at hj; omega
    rw [List.take_take, Nat.min_eq_left (by omega)]; exact hsq j (by omega))
  have hopen_k : qk.finishAt = none := by
    cases hfk : qk.finishAt with
    | none => rfl
    | some f' =>
      have hlt_f' : f' < k := by
        have := (hsw_k.lt i qk hqk).2 f' hfk
        rw [List.length_take, Nat.min_eq_left hle] at this; exact this
      have hfr := attempt_frozen_of_finished m es hv hsq hle hqk (by simp [hfk]) es.length hle (Nat.le_refl _)
      rw [List.take_length, hidx] at hfr; cases hfr
      have := hfin_k f' hfk; omega
  exact ⟨(hsw_k.win.open_iff i qk hqk).mp hopen_k, qk, hqk, hopen_k⟩

/-- `AttemptBeginNoChild` at the selected attempt's begin cut `base`! -/
theorem attempt_begin_no_child (m : Model) (tr : Trace)
    (hv : (monAt m tr.edges).valid = true)
    (hsq : ∀ k < tr.edges.length, Send82Quiet (monAt m (tr.edges.take k)))
    {i : Nat} {q : Attempt} (hidx : (monAt m tr.edges).attempts[i]? = some q)
    (hne : attemptEdges tr q ≠ []) :
    AttemptBeginNoChild ((tr.edges.take ((q.finishAt.getD tr.edges.length) + 1)).take (q.beginAt + 1)) := by
  obtain ⟨hlt_b, hfin_b, ⟨q0, hq0, _, hch0, hwa0, _⟩, hact_win⟩ :=
    attempt_birth_and_active m tr.edges hv hsq hidx
  have hbase_le : q.beginAt + 1 ≤ (q.finishAt.getD tr.edges.length) + 1 := by
    cases hf : q.finishAt with
    | none => simp; omega
    | some f => simp; exact (hfin_b f hf).1
  have hbase_eq : (tr.edges.take ((q.finishAt.getD tr.edges.length) + 1)).take (q.beginAt + 1) =
      tr.edges.take (q.beginAt + 1) := by
    rw [List.take_take, Nat.min_eq_left hbase_le]
  rw [AttemptBeginNoChild, hbase_eq]
  have hv0 : (monAt m (tr.edges.take (q.beginAt + 1))).valid = true :=
    monAt_valid_take hv (q.beginAt + 1)
  rw [outstandingChild_eq_active m _ hv0]
  have hfin_cond : ∀ f, q.finishAt = some f → q.beginAt + 1 ≤ f := by
    intro f hf
    exact Classical.byContradiction fun hnot => by
      have hle : f + 1 ≤ q.beginAt + 1 := by omega
      apply hne
      simp [attemptEdges, hf, List.drop_eq_nil_iff, List.length_take]
      omega
  obtain ⟨hact0, q0', hq0', _⟩ := hact_win (q.beginAt + 1) (Nat.le_refl _) (by omega) hfin_cond
  rw [hq0] at hq0'; cases hq0'
  simp [activeChild, hact0, hq0, hch0, hwa0]

/-- Indexing helper relating `attemptEdges tr q = prior ++ fork :: suffix` to `tr.edges`. -/
private theorem attemptEdges_decomp {tr : Trace} {q : Attempt} {prior suffix : List Edge} {fork : Edge}
    (hcut : attemptEdges tr q = prior ++ fork :: suffix)
    (hlt_b : q.beginAt < tr.edges.length)
    (hfin_b : ∀ f, q.finishAt = some f → q.beginAt ≤ f ∧ f < tr.edges.length) :
    let n := (q.finishAt.getD tr.edges.length) + 1
    q.beginAt + 1 + (prior.length + 1 + suffix.length) = min n tr.edges.length ∧
    (∀ f, q.finishAt = some f → q.beginAt + 1 + (prior.length + 1 + suffix.length) = f + 1) ∧
    (∀ j, j < prior.length → tr.edges[q.beginAt + 1 + j]? = prior[j]?) ∧
    tr.edges[q.beginAt + 1 + prior.length]? = some fork ∧
    (∀ j, j < suffix.length → tr.edges[q.beginAt + 1 + prior.length + 1 + j]? = suffix[j]?) ∧
    (∀ j, j ≤ prior.length →
      (tr.edges.take n).take (q.beginAt + 1) ++ prior.take j = tr.edges.take (q.beginAt + 1 + j)) := by
  intro n
  have hle_b : q.beginAt + 1 ≤ min n tr.edges.length := by
    have hne : (attemptEdges tr q).length ≠ 0 := by rw [hcut]; simp
    simp [attemptEdges] at hne; omega
  have hlen : (attemptEdges tr q).length = prior.length + 1 + suffix.length := by
    rw [hcut]; simp; omega
  have hlen' : (attemptEdges tr q).length = min n tr.edges.length - (q.beginAt + 1) := by
    simp [attemptEdges, n]
  have htot : q.beginAt + 1 + (prior.length + 1 + suffix.length) = min n tr.edges.length := by omega
  have htot_f : ∀ f, q.finishAt = some f → q.beginAt + 1 + (prior.length + 1 + suffix.length) = f + 1 := by
    intro f hf
    have hlt := (hfin_b f hf).2
    have hn : n = f + 1 := by simp [n, hf]
    omega
  have hget_at : ∀ m, m < prior.length + 1 + suffix.length →
      tr.edges[q.beginAt + 1 + m]? = (prior ++ fork :: suffix)[m]? := by
    intro m hm
    rw [← hcut, attemptEdges_getElem]
    have hcond : q.beginAt + 1 + m ≤ q.finishAt.getD tr.edges.length := by omega
    rw [ite_eq_left hcond]
  refine ⟨htot, htot_f, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hget_at j (by omega), List.getElem?_append_left hj]
  · rw [hget_at prior.length (by omega), List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · intro j hj
    have h1 := hget_at (prior.length + 1 + j) (by omega)
    rw [show q.beginAt + 1 + prior.length + 1 + j = q.beginAt + 1 + (prior.length + 1 + j) by omega,
      h1, List.getElem?_append_right (by omega)]
    have hsub : prior.length + 1 + j - prior.length = j + 1 := by omega
    rw [hsub]; rfl
  · intro j hj
    have hbase : (tr.edges.take n).take (q.beginAt + 1) = tr.edges.take (q.beginAt + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hbase]
    apply List.ext_getElem?
    intro idx
    by_cases h1 : idx < q.beginAt + 1
    · rw [List.getElem?_append_left (by rw [List.length_take]; omega),
        List.getElem?_take_of_lt h1, List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem?_append_right (by rw [List.length_take]; omega)]
      have hlen_t : (tr.edges.take (q.beginAt + 1)).length = q.beginAt + 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      rw [hlen_t]
      by_cases h2 : idx - (q.beginAt + 1) < j
      · rw [List.getElem?_take_of_lt h2, List.getElem?_take_of_lt (by omega)]
        have heq := hget_at (idx - (q.beginAt + 1)) (by omega)
        rw [List.getElem?_append_left (by omega)] at heq
        have hidx_eq : q.beginAt + 1 + (idx - (q.beginAt + 1)) = idx := by omega
        rw [hidx_eq] at heq; exact heq.symm
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- Master lemma on a forked attempt `attemptEdges tr q = prior ++ fork :: suffix`:
    exports `AttemptPriorForksFail`, pre-fork no-kill, pre-fork no-completed-wait,
    suffix no-fork, active window, and suffix pipe/child constancy! -/
theorem attempt_fork_window (m : Model) (tr : Trace)
    (hv : (monAt m tr.edges).valid = true)
    (hsq : ∀ k < tr.edges.length, Send82Quiet (monAt m (tr.edges.take k)))
    {i : Nat} {q : Attempt} (hidx : (monAt m tr.edges).attempts[i]? = some q)
    {prior suffix : List Edge} {fork : Edge} {c : Call} {tid : Tid}
    (hcut : attemptEdges tr q = prior ++ fork :: suffix)
    (hcall : fork.call = some c) (hwho : c.tid = pid1) (hnr : c.nr = 57)
    (hres : c.result = some (Int.ofNat tid.val)) (hpos : 0 < tid.val) :
    AttemptPriorForksFail prior ∧
    (∀ e ∈ prior, ∀ c', e.call = some c' → c'.tid = pid1 → c'.nr ≠ 62) ∧
    (∀ e ∈ prior, ∀ c' n', e.call = some c' → c'.tid = pid1 → c'.nr = 61 → c'.result = some n' → False) ∧
    (∀ e ∈ suffix, ∀ c' n', e.call = some c' → c'.tid = pid1 → c'.nr = 57 → c'.result = some n' → False) ∧
    (∀ k < prior.length + 1 + suffix.length,
      (monAt m (tr.edges.take (q.beginAt + 1 + k))).active = some i ∧
      ∃ qk, (monAt m (tr.edges.take (q.beginAt + 1 + k))).attempts[i]? = some qk ∧ qk.finishAt = none) ∧
    (∀ k ≤ prior.length,
      ∃ qk, (monAt m (tr.edges.take (q.beginAt + 1 + k))).attempts[i]? = some qk ∧ qk.child = none) ∧
    (∀ k ≤ suffix.length,
      ∃ qk, (monAt m (tr.edges.take (q.beginAt + 1 + prior.length + 1 + k))).attempts[i]? = some qk ∧
        qk.pipes = q.pipes ∧ qk.child = some tid) := by
  obtain ⟨hlt_b, hfin_b, ⟨q0, hq0, _, _, _, _⟩, hact_win⟩ :=
    attempt_birth_and_active m tr.edges hv hsq hidx
  obtain ⟨htot, htot_f, hget_prior, hget_fork, hget_suffix, _⟩ :=
    attemptEdges_decomp hcut hlt_b hfin_b
  have hle_end : q.beginAt + 1 + (prior.length + 1 + suffix.length) ≤ tr.edges.length := by
    rw [htot]; exact Nat.min_le_right _ _
  have hact_all : ∀ k < prior.length + 1 + suffix.length,
      (monAt m (tr.edges.take (q.beginAt + 1 + k))).active = some i ∧
      ∃ qk, (monAt m (tr.edges.take (q.beginAt + 1 + k))).attempts[i]? = some qk ∧ qk.finishAt = none := by
    intro k hk
    exact hact_win (q.beginAt + 1 + k) (by omega) (by omega) (fun f hf => by
      have := htot_f f hf; omega)
  -- At the fork edge itself:
  obtain ⟨hact_fk, qfk, hqfk, _⟩ := hact_all prior.length (by omega)
  have hstep_fk := stepEvo_at m tr.edges hv hsq hget_fork
  obtain ⟨qfk', hqfk', _, _, _, _, hfk_pos, _, _, _, _⟩ := hstep_fk.active_evo i qfk hact_fk hqfk
  have hpos_int : Int.ofNat tid.val > 0 := by rw [Int.ofNat_eq_natCast]; omega
  obtain ⟨hfk_none, hfk_child⟩ := hfk_pos c (Int.ofNat tid.val) hcall hwho hnr hres hpos_int
  have htid_eq : (⟨(Int.ofNat tid.val).toNat⟩ : Tid) = tid := by
    cases tid; simp [Int.ofNat_eq_natCast]
  rw [htid_eq] at hfk_child
  -- Child is `none` at every `k ≤ prior.length` (since `child.isSome` is sticky across active steps!):
  have hchild_none_prior : ∀ k ≤ prior.length,
      ∃ qk, (monAt m (tr.edges.take (q.beginAt + 1 + k))).attempts[i]? = some qk ∧ qk.child = none := by
    intro k hk
    obtain ⟨_, qk, hqk, _⟩ := hact_all k (by omega)
    refine ⟨qk, hqk, ?_⟩
    cases hck : qk.child with
    | none => rfl
    | some tid' =>
      -- Sticky forward from `k` to `prior.length`:
      have hsticky : ∀ d, k + d ≤ prior.length →
          ∃ qd, (monAt m (tr.edges.take (q.beginAt + 1 + (k + d)))).attempts[i]? = some qd ∧ qd.child = some tid' := by
        intro d
        induction d with
        | zero => intro _; exact ⟨qk, hqk, hck⟩
        | succ d ih =>
          intro hd
          obtain ⟨qd, hqd, hcd⟩ := ih (by omega)
          obtain ⟨hact_d, qd', hqd', _⟩ := hact_all (k + d) (by omega)
          rw [hqd] at hqd'; cases hqd'
          cases hge_e : tr.edges[q.beginAt + 1 + (k + d)]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp hge_e) (by omega)
          | some e =>
            have hst := stepEvo_at m tr.edges hv hsq hge_e
            obtain ⟨qd'', hqd'', _, _, hch_keep, _⟩ := hst.active_evo i qd hact_d hqd
            have hidx_eq : q.beginAt + 1 + (k + (d + 1)) = q.beginAt + 1 + (k + d) + 1 := by omega
            rw [hidx_eq, monAt_take_succ m tr.edges hge_e]
            exact ⟨qd'', hqd'', (hch_keep (by simp [hcd])).trans hcd⟩
      obtain ⟨qf2, hqf2, hcf2⟩ := hsticky (prior.length - k) (by omega)
      have hidx_eq : k + (prior.length - k) = prior.length := by omega
      rw [hidx_eq, hqfk] at hqf2; cases hqf2; rw [hfk_none] at hcf2; cases hcf2
  -- Suffix: from `q.beginAt + 1 + prior.length + 1` onwards to `tr.edges.length`, `child = some tid` and `pipes` is frozen!
  have hchild_pipes_after : ∀ k, q.beginAt + 1 + prior.length + 1 ≤ k → k ≤ tr.edges.length →
      ∃ qk, (monAt m (tr.edges.take k)).attempts[i]? = some qk ∧ qk.child = some tid ∧
        (∀ q1, (monAt m (tr.edges.take (q.beginAt + 1 + prior.length + 1))).attempts[i]? = some q1 →
          qk.pipes = q1.pipes) := by
    intro k hk hle
    have hq1_at : (monAt m (tr.edges.take (q.beginAt + 1 + prior.length + 1))).attempts[i]? = some qfk' := by
      rw [monAt_take_succ m tr.edges hget_fork]; exact hqfk'
    induction k with
    | zero => omega
    | succ n ih =>
      by_cases h1 : q.beginAt + 1 + prior.length + 1 ≤ n
      · obtain ⟨qn, hqn, hcn, hpn⟩ := ih h1 (by omega)
        cases hge_e : tr.edges[n]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp hge_e) (by omega)
        | some e =>
          have hst := stepEvo_at m tr.edges hv hsq hge_e
          rw [monAt_take_succ m tr.edges hge_e]
          by_cases hact : (monAt m (tr.edges.take n)).active = some i
          · obtain ⟨qn', hqn', _, _, hch_keep, _, _, _, _, _, hpi⟩ := hst.active_evo i qn hact hqn
            have hcn' : qn'.child = some tid := (hch_keep (by simp [hcn])).trans hcn
            have hpi' : qn'.pipes = qn.pipes := by
              rcases hpi with heq | ⟨hcnone, _⟩
              · exact heq
              · rw [hcn] at hcnone; cases hcnone
            exact ⟨qn', hqn', hcn', fun q1 hq1 => hpi'.trans (hpn q1 hq1)⟩
          · have hlt_sz : i < (monAt m (tr.edges.take n)).attempts.size :=
              (Array.getElem?_eq_some_iff.mp hqn).1
            exact ⟨qn, (hst.inactive_eq i hact hlt_sz).trans hqn, hcn, hpn⟩
      · have heq : n + 1 = q.beginAt + 1 + prior.length + 1 := by omega
        rw [heq]
        exact ⟨qfk', hq1_at, hfk_child, fun q1 hq1 => by rw [hq1_at] at hq1; cases hq1; rfl⟩
  have hpipes_end : ∀ k, q.beginAt + 1 + prior.length + 1 ≤ k → k ≤ tr.edges.length →
      ∃ qk, (monAt m (tr.edges.take k)).attempts[i]? = some qk ∧ qk.pipes = q.pipes ∧ qk.child = some tid := by
    have hq1_at : (monAt m (tr.edges.take (q.beginAt + 1 + prior.length + 1))).attempts[i]? = some qfk' := by
      rw [monAt_take_succ m tr.edges hget_fork]; exact hqfk'
    obtain ⟨qend, hqend, _, hpend⟩ :=
      hchild_pipes_after tr.edges.length (by omega) (Nat.le_refl _)
    rw [List.take_length, hidx] at hqend; cases hqend
    have hqfk_pipes : qfk'.pipes = q.pipes := (hpend qfk' hq1_at).symm
    intro k hk hle
    obtain ⟨qk, hqk, hck, hpk⟩ := hchild_pipes_after k hk hle
    exact ⟨qk, hqk, (hpk qfk' hq1_at).trans hqfk_pipes, hck⟩
  refine ⟨?_, ?_, ?_, ?_, hact_all, hchild_none_prior, ?_⟩
  · -- AttemptPriorForksFail prior
    intro e hmem c' hc' hw' hnr' n' hr'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hge : tr.edges[q.beginAt + 1 + j]? = some prior[j] := by
      rw [hget_prior j hj, List.getElem?_eq_getElem hj]
    obtain ⟨hact_j, qj, hqj, _⟩ := hact_all j (by omega)
    have hst := stepEvo_at m tr.edges hv hsq hge
    obtain ⟨qj', hqj', _, _, _, _, hpos_j, _⟩ := hst.active_evo i qj hact_j hqj
    exact Classical.byContradiction fun hgt => by
      have hpos' : n' > 0 := by omega
      obtain ⟨_, hch'⟩ := hpos_j c' n' hc' hw' hnr' hr' hpos'
      obtain ⟨qnext, hqnext, hchnext⟩ := hchild_none_prior (j + 1) (by omega)
      have hidx_eq : q.beginAt + 1 + (j + 1) = q.beginAt + 1 + j + 1 := by omega
      rw [hidx_eq, monAt_take_succ m tr.edges hge] at hqnext
      rw [hqj'] at hqnext; cases hqnext; rw [hchnext] at hch'; cases hch'
  · -- pre-fork no kill
    intro e hmem c' hc' hw'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hge : tr.edges[q.beginAt + 1 + j]? = some prior[j] := by
      rw [hget_prior j hj, List.getElem?_eq_getElem hj]
    obtain ⟨hact_j, qj, hqj, _⟩ := hact_all j (by omega)
    obtain ⟨qj2, hqj2, hchj⟩ := hchild_none_prior j (by omega)
    rw [hqj] at hqj2; cases hqj2
    have hst := stepEvo_at m tr.edges hv hsq hge
    obtain ⟨_, _, _, _, _, _, _, _, hno62, _⟩ := hst.active_evo i qj hact_j hqj
    exact hno62 hchj c' hc' hw'
  · -- pre-fork no completed wait4
    intro e hmem c' n' hc' hw' hnr' hr'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hge : tr.edges[q.beginAt + 1 + j]? = some prior[j] := by
      rw [hget_prior j hj, List.getElem?_eq_getElem hj]
    obtain ⟨hact_j, qj, hqj, _⟩ := hact_all j (by omega)
    obtain ⟨qj2, hqj2, hchj⟩ := hchild_none_prior j (by omega)
    rw [hqj] at hqj2; cases hqj2
    have hst := stepEvo_at m tr.edges hv hsq hge
    obtain ⟨_, _, _, _, _, _, _, _, _, hwait_term, _⟩ := hst.active_evo i qj hact_j hqj
    have hterm_j1 : isTerminalPhase (monAt m (tr.edges.take (q.beginAt + 1 + j + 1))).session.phase = true := by
      rw [monAt_take_succ m tr.edges hge]
      exact hwait_term hchj c' n' hc' hw' hnr' hr'
    -- Propagate `isTerminalPhase` forward from `q.beginAt + 1 + j + 1` to `q.beginAt + 1 + prior.length`:
    have hterm_prop : ∀ d, q.beginAt + 1 + j + 1 + d ≤ q.beginAt + 1 + prior.length →
        isTerminalPhase (monAt m (tr.edges.take (q.beginAt + 1 + j + 1 + d))).session.phase = true := by
      intro d
      induction d with
      | zero => intro _; simpa using hterm_j1
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        cases hge_d : tr.edges[q.beginAt + 1 + j + 1 + d]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp hge_d) (by omega)
        | some ed =>
          have hst_d := stepEvo_at m tr.edges hv hsq hge_d
          have hidx_eq : q.beginAt + 1 + j + 1 + (d + 1) = q.beginAt + 1 + j + 1 + d + 1 := by omega
          rw [hidx_eq, monAt_take_succ m tr.edges hge_d]
          exact hst_d.term_mono hprev
    have hterm_fk : isTerminalPhase (monAt m (tr.edges.take (q.beginAt + 1 + prior.length))).session.phase = true := by
      have h := hterm_prop (prior.length - (j + 1)) (by omega)
      have heq : q.beginAt + 1 + j + 1 + (prior.length - (j + 1)) = q.beginAt + 1 + prior.length := by omega
      rw [heq] at h; exact h
    exact hstep_fk.term_no_fork hterm_fk c (Int.ofNat tid.val) hcall hwho hnr hres
  · -- suffix no completed fork
    intro e hmem c' n' hc' hw' hnr' hr'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hge : tr.edges[q.beginAt + 1 + prior.length + 1 + j]? = some suffix[j] := by
      rw [hget_suffix j hj, List.getElem?_eq_getElem hj]
    obtain ⟨hact_j, qj, hqj, _⟩ := hact_all (prior.length + 1 + j) (by omega)
    have hidx_eq : q.beginAt + 1 + (prior.length + 1 + j) = q.beginAt + 1 + prior.length + 1 + j := by omega
    rw [hidx_eq] at hact_j hqj
    obtain ⟨qj2, hqj2, _, hchj⟩ := hpipes_end (q.beginAt + 1 + prior.length + 1 + j) (by omega) (by omega)
    rw [hqj] at hqj2; cases hqj2
    have hst := stepEvo_at m tr.edges hv hsq hge
    obtain ⟨_, _, _, _, _, _, _, hnofk, _⟩ := hst.active_evo i qj hact_j hqj
    exact hnofk (by simp [hchj]) c' n' hc' hw' hnr' hr'
  · -- suffix pipes and child constancy
    intro k hk
    exact hpipes_end (q.beginAt + 1 + prior.length + 1 + k) (by omega) (by omega)

/-- Status-pipe and output-pipe birth inside `prior`: when `q.pipes[2]? = some status`,
    `q.pipes.size = 3`, both `q.pipes[1]` and `q.pipes[2] = status` are created by PID-1 `pipe2`
    strictly inside `prior` at indices `p1 < p2 < prior.length`, at `base ++ prior.take p2`
    attempt `i` is active with `pipes.size = 2`, and `pipes = q.pipes` from `p2 + 1` through `prior.length`. -/
theorem attempt_pipes_birth (m : Model) (tr : Trace)
    (hv : (monAt m tr.edges).valid = true)
    (hsq : ∀ k < tr.edges.length, Send82Quiet (monAt m (tr.edges.take k)))
    {i : Nat} {q : Attempt} (hidx : (monAt m tr.edges).attempts[i]? = some q)
    {prior suffix : List Edge} {fork : Edge} {c : Call} {tid : Tid} {status : PipeId}
    (hcut : attemptEdges tr q = prior ++ fork :: suffix)
    (hcall : fork.call = some c) (hwho : c.tid = pid1) (hnr : c.nr = 57)
    (hres : c.result = some (Int.ofNat tid.val)) (hpos : 0 < tid.val)
    (hpipe2 : q.pipes[2]? = some status) :
    let base := (tr.edges.take ((q.finishAt.getD tr.edges.length) + 1)).take (q.beginAt + 1)
    q.pipes.size = 3 ∧
    ∃ (inp out : PipeId) (p1 p2 : Nat) (e1 e2 : Edge) (c1 c2 : Call),
      p1 < p2 ∧ p2 < prior.length ∧
      q.pipes[0]? = some inp ∧ q.pipes[1]? = some out ∧
      prior[p1]? = some e1 ∧ e1.call = some c1 ∧ c1.tid = pid1 ∧ c1.nr = 293 ∧ createdPipe e1 c1 = some out ∧
      prior[p2]? = some e2 ∧ e2.call = some c2 ∧ c2.tid = pid1 ∧ c2.nr = 293 ∧ createdPipe e2 c2 = some status ∧
      (monAt m (base ++ prior.take p2)).active = some i ∧
      (∃ q2, (monAt m (base ++ prior.take p2)).attempts[i]? = some q2 ∧
        q2.pipes.size = 2 ∧ q2.pipes[0]? = some inp ∧ q2.pipes[1]? = some out) ∧
      (∀ j, p2 < j → j ≤ prior.length →
        ∃ qj, (monAt m (base ++ prior.take j)).attempts[i]? = some qj ∧ qj.pipes = q.pipes) := by
  intro base
  obtain ⟨hlt_b, hfin_b, ⟨q0, hq0, _, _, _, hp0_le⟩, _⟩ :=
    attempt_birth_and_active m tr.edges hv hsq hidx
  obtain ⟨htot, _, hget_prior, hget_fork, _, hbase_prior⟩ :=
    attemptEdges_decomp hcut hlt_b hfin_b
  obtain ⟨_, _, _, _, hact_all, _, hsuf_pc⟩ :=
    attempt_fork_window m tr hv hsq hidx hcut hcall hwho hnr hres hpos
  have hsw_end := strictWindowInv_monAt m tr.edges hsq
  have hq_psz : q.pipes.size = 3 := by
    have hge := (Array.getElem?_eq_some_iff.mp hpipe2).1
    have hle := hsw_end.win.pipes_le i q hidx
    omega
  -- At `fork.before` (`j = prior.length`), `qfk.pipes = q.pipes`!
  obtain ⟨hact_fk, qfk, hqfk, _⟩ := hact_all prior.length (by omega)
  have hqfk_pipes : qfk.pipes = q.pipes := by
    have hstep_fk := stepEvo_at m tr.edges hv hsq hget_fork
    obtain ⟨qfk', hqfk', _, _, _, _, _, _, _, _, hpi⟩ := hstep_fk.active_evo i qfk hact_fk hqfk
    have hpi_eq : qfk'.pipes = qfk.pipes := by
      rcases hpi with heq | ⟨_, _, c', _, hc', _, hnr', _⟩
      · exact heq
      · rw [hcall] at hc'; cases hc'; omega
    obtain ⟨q1, hq1, hp1, _⟩ := hsuf_pc 0 (Nat.zero_le _)
    rw [Nat.add_zero, monAt_take_succ m tr.edges hget_fork] at hq1
    rw [hqfk'] at hq1; cases hq1
    exact hpi_eq.symm.trans hp1
  -- Extract `inp` and `out`:
  have h0 : ∃ inp, q.pipes[0]? = some inp := ⟨q.pipes[0]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  have h1 : ∃ out, q.pipes[1]? = some out := ⟨q.pipes[1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨inp, hinp⟩ := h0
  obtain ⟨out, hout⟩ := h1
  -- Helper: across `prior`, `pipes` only ever grows by `push id` at a `pipe2` edge!
  have hprior_step : ∀ j < prior.length,
      ∃ qj qj' e,
        prior[j]? = some e ∧
        (monAt m (tr.edges.take (q.beginAt + 1 + j))).active = some i ∧
        (monAt m (tr.edges.take (q.beginAt + 1 + j))).attempts[i]? = some qj ∧
        (monAt m (tr.edges.take (q.beginAt + 1 + (j + 1)))).attempts[i]? = some qj' ∧
        (qj'.pipes = qj.pipes ∨
          (qj.pipes.size < 3 ∧ ∃ c' id, e.call = some c' ∧ c'.tid = pid1 ∧ c'.nr = 293 ∧
            createdPipe e c' = some id ∧ qj'.pipes = qj.pipes.push id)) := by
    intro j hj
    have hge : tr.edges[q.beginAt + 1 + j]? = some prior[j] := by
      rw [hget_prior j hj, List.getElem?_eq_getElem hj]
    obtain ⟨hact_j, qj, hqj, _⟩ := hact_all j (by omega)
    have hst := stepEvo_at m tr.edges hv hsq hge
    obtain ⟨qj', hqj', _, _, _, _, _, _, _, _, hpi⟩ := hst.active_evo i qj hact_j hqj
    have hidx_eq : q.beginAt + 1 + (j + 1) = q.beginAt + 1 + j + 1 := by omega
    refine ⟨qj, qj', prior[j], List.getElem?_eq_getElem hj, hact_j, hqj, ?_, ?_⟩
    · rw [hidx_eq, monAt_take_succ m tr.edges hge]; exact hqj'
    · rcases hpi with heq | ⟨_, hlt, rest⟩
      · exact Or.inl heq
      · exact Or.inr ⟨hlt, rest⟩
  -- Once `pipes.size = 3` at `j ≤ prior.length`, `pipes` stays constant up to `prior.length` (hence `= q.pipes`)!
  have hpipes_eq_of_3 : ∀ j, j ≤ prior.length →
      ∀ qj, (monAt m (tr.edges.take (q.beginAt + 1 + j))).attempts[i]? = some qj →
      qj.pipes.size = 3 → qj.pipes = q.pipes := by
    intro j hj
    -- Prove by reverse induction on `prior.length - j`:
    suffices ∀ d j, j + d = prior.length →
        ∀ qj, (monAt m (tr.edges.take (q.beginAt + 1 + j))).attempts[i]? = some qj →
        qj.pipes.size = 3 → qj.pipes = q.pipes from
      this (prior.length - j) j (by omega)
    intro d
    induction d with
    | zero =>
      intro j hjd qj hqj _
      have hj_eq : j = prior.length := by omega
      subst hj_eq; rw [hqfk] at hqj; cases hqj; exact hqfk_pipes
    | succ d ih =>
      intro j hjd qj hqj hsz3
      obtain ⟨qj1, qj', _, _, _, hqj1, hqj', hpi⟩ := hprior_step j (by omega)
      rw [hqj] at hqj1; cases hqj1
      have heq : qj'.pipes = qj.pipes := by
        rcases hpi with heq | ⟨hlt, _⟩
        · exact heq
        · omega
      exact heq.symm.trans (ih (j + 1) (by omega) qj' hqj' ((congrArg Array.size heq).trans hsz3))
  -- Also `pipes` at any `j ≤ prior.length` is a prefix of `q.pipes`!
  have hpipes_prefix : ∀ j, j ≤ prior.length →
      ∀ qj, (monAt m (tr.edges.take (q.beginAt + 1 + j))).attempts[i]? = some qj →
      qj.pipes.size ≤ 3 ∧ ∀ idx < qj.pipes.size, qj.pipes[idx]? = q.pipes[idx]? := by
    suffices ∀ d j, j + d = prior.length →
        ∀ qj, (monAt m (tr.edges.take (q.beginAt + 1 + j))).attempts[i]? = some qj →
        qj.pipes.size ≤ 3 ∧ ∀ idx < qj.pipes.size, qj.pipes[idx]? = q.pipes[idx]? from
      fun j hj => this (prior.length - j) j (by omega)
    intro d
    induction d with
    | zero =>
      intro j hjd qj hqj
      have hj_eq : j = prior.length := by omega
      subst hj_eq; rw [hqfk] at hqj; cases hqj
      exact ⟨by rw [hqfk_pipes, hq_psz]; exact Nat.le_refl _, fun _ _ => by rw [hqfk_pipes]⟩
    | succ d ih =>
      intro j hjd qj hqj
      obtain ⟨qj1, qj', _, _, _, hqj1, hqj', hpi⟩ := hprior_step j (by omega)
      rw [hqj] at hqj1; cases hqj1
      obtain ⟨hle', hpre'⟩ := ih (j + 1) (by omega) qj' hqj'
      rcases hpi with heq | ⟨hlt, _, _, _, _, _, _, hpush⟩
      · exact ⟨by rw [← heq]; exact hle', fun idx hidx' => by rw [← heq]; exact hpre' idx (by rw [heq]; exact hidx')⟩
      · refine ⟨by omega, fun idx hidx' => ?_⟩
        have h1 := hpre' idx (by rw [hpush, Array.size_push]; omega)
        rw [hpush, Array.getElem?_push, ite_eq_right (by omega)] at h1
        exact h1
  -- Discrete IVT: find the transition from size `target` to `target + 1` in `[0, bound]`!
  have hfind_step : ∀ (target bound : Nat) (qlo qhi : Attempt),
      bound ≤ prior.length →
      (monAt m (tr.edges.take (q.beginAt + 1 + 0))).attempts[i]? = some qlo →
      qlo.pipes.size ≤ target →
      (monAt m (tr.edges.take (q.beginAt + 1 + bound))).attempts[i]? = some qhi →
      target < qhi.pipes.size →
      ∃ p e c' id qp qp', p < bound ∧
        prior[p]? = some e ∧
        (monAt m (tr.edges.take (q.beginAt + 1 + p))).active = some i ∧
        (monAt m (tr.edges.take (q.beginAt + 1 + p))).attempts[i]? = some qp ∧
        (monAt m (tr.edges.take (q.beginAt + 1 + (p + 1)))).attempts[i]? = some qp' ∧
        qp.pipes.size = target ∧
        e.call = some c' ∧ c'.tid = pid1 ∧ c'.nr = 293 ∧ createdPipe e c' = some id ∧
        qp'.pipes = qp.pipes.push id := by
    intro target bound
    induction bound with
    | zero =>
      intro qlo qhi _ hlo hle hhi hlt
      rw [hlo] at hhi; cases hhi; omega
    | succ b ih =>
      intro qlo qhi hb hlo hle hhi hlt
      obtain ⟨qb, qb', eb, heb, hact_b, hqb, hqb', hpi⟩ := hprior_step b (by omega)
      rw [hhi] at hqb'; cases hqb'
      by_cases hgt : target < qb.pipes.size
      · obtain ⟨p, e, c', id, qp, qp', hp, rest⟩ := ih qlo qb (by omega) hlo hle hqb hgt
        exact ⟨p, e, c', id, qp, qp', by omega, rest⟩
      · rcases hpi with heq | ⟨_, c', id, hc', hw', hnr', hcre', hpush⟩
        · rw [heq] at hlt; omega
        · have hsz_eq : qb.pipes.size = target := by rw [hpush, Array.size_push] at hlt; omega
          exact ⟨b, eb, c', id, qb, qhi, Nat.lt_succ_self b, heb, hact_b, hqb, hhi, hsz_eq,
            hc', hw', hnr', hcre', hpush⟩
  -- Find `p2` (size 2 → 3) in `[0, prior.length]`:
  have hq0_0 : (monAt m (tr.edges.take (q.beginAt + 1 + 0))).attempts[i]? = some q0 := by simpa using hq0
  obtain ⟨p2, e2, c2, id2, qp2, qp2', hp2_lt, he2, hact_p2, hqp2, hqp2', hsz2, hc2, hw2, hnr2, hcre2, hpush2⟩ :=
    hfind_step 2 prior.length q0 qfk (Nat.le_refl _) hq0_0 (by omega) hqfk (by rw [hqfk_pipes, hq_psz]; omega)
  -- Find `p1` (size 1 → 2) in `[0, p2]`:
  obtain ⟨p1, e1, c1, id1, qp1, qp1', hp1_lt, he1, _, hqp1, hqp1', hsz1, hc1, hw1, hnr1, hcre1, hpush1⟩ :=
    hfind_step 1 p2 q0 qp2 (by omega) hq0_0 hp0_le hqp2 (by omega)
  -- Identify `id1 = out` and `id2 = status` via `hpipes_prefix`:
  have hid1 : id1 = out := by
    have hpre := (hpipes_prefix (p1 + 1) (by omega) qp1' hqp1').2 1 (by rw [hpush1, Array.size_push, hsz1]; omega)
    rw [hpush1, Array.getElem?_push, ite_eq_left (by omega), hout] at hpre
    exact Option.some.inj hpre
  have hid2 : id2 = status := by
    have hpre := (hpipes_prefix (p2 + 1) (by omega) qp2' hqp2').2 2 (by rw [hpush2, Array.size_push, hsz2]; omega)
    rw [hpush2, Array.getElem?_push, ite_eq_left (by omega), hpipe2] at hpre
    exact Option.some.inj hpre
  rcases hid1.symm with rfl; rcases hid2.symm with rfl
  -- Identify `qp2.pipes[0]? = some inp` and `qp2.pipes[1]? = some out`:
  have hqp2_0 : qp2.pipes[0]? = some inp :=
    ((hpipes_prefix p2 (by omega) qp2 hqp2).2 0 (by omega)).trans hinp
  have hqp2_1 : qp2.pipes[1]? = some out :=
    ((hpipes_prefix p2 (by omega) qp2 hqp2).2 1 (by omega)).trans hout
  -- For `p2 < j ≤ prior.length`, `pipes` stays `= q.pipes`:
  have hpost_pipes : ∀ j, p2 < j → j ≤ prior.length →
      ∃ qj, (monAt m (base ++ prior.take j)).attempts[i]? = some qj ∧ qj.pipes = q.pipes := by
    intro j hgt hle
    rw [hbase_prior j hle]
    obtain ⟨_, qj, hqj, _⟩ := hact_all j (by omega)
    -- Show `qj.pipes.size = 3` by forward induction from `p2 + 1` to `j`:
    have hsz_j : ∀ d, p2 + 1 + d ≤ prior.length →
        ∀ qd, (monAt m (tr.edges.take (q.beginAt + 1 + (p2 + 1 + d)))).attempts[i]? = some qd →
        qd.pipes.size = 3 := by
      intro d
      induction d with
      | zero =>
        intro _ qd hqd; rw [Nat.add_zero, hqp2'] at hqd; cases hqd
        rw [hpush2, Array.size_push, hsz2]
      | succ d ih =>
        intro hd qd hqd
        obtain ⟨qp, qp', _, _, _, hqp, hqp', hpi⟩ := hprior_step (p2 + 1 + d) (by omega)
        have hidx_eq : p2 + 1 + (d + 1) = p2 + 1 + d + 1 := by omega
        rw [← hidx_eq, hqd] at hqp'; cases hqp'
        have h3 := ih (by omega) qp hqp
        rcases hpi with heq | ⟨hlt, _⟩
        · rw [heq]; exact h3
        · omega
    have h3 : qj.pipes.size = 3 := by
      have h := hsz_j (j - (p2 + 1)) (by omega)
      have heq : p2 + 1 + (j - (p2 + 1)) = j := by omega
      rw [heq] at h; exact h qj hqj
    exact ⟨qj, hqj, hpipes_eq_of_3 j hle qj hqj h3⟩
  refine ⟨hq_psz, inp, out, p1, p2, e1, e2, c1, c2, hp1_lt, hp2_lt, hinp, hout,
    he1, hc1, hw1, hnr1, hcre1, he2, hc2, hw2, hnr2, hcre2, ?_, ?_, hpost_pipes⟩
  · rw [hbase_prior p2 (by omega)]; exact hact_p2
  · rw [hbase_prior p2 (by omega)]; exact ⟨qp2, hqp2, hsz2, hqp2_0, hqp2_1⟩

end ProvableZdr.Gate.Proof.Launch
