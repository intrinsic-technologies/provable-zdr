import ProvableZdr.Gate.Contracts.Reply.SessionParse

/-! One session step keeps the parse relation: the dispatched records are
the leading records of the wire bytes fed so far, and the parser stage
matches the phase. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def
  sealBeforeSleep_def noChild_def drain_def)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Pause" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause

/-- The bytes an input appends to the session's stream. -/
def wireOf : Input → ByteArray
  | .wire b => b
  | _ => .empty

/-- What `advance` may do to the pending buffer and to a LOAD phase. -/
def AdvOk (s : Session) (input : Input) (a : Session) : Prop :=
  (a.pending = s.pending ++ wireOf input ∨ cls a.phase = .done) ∧
    (∀ sk, a.phase = .load sk → keyOf s.phase = some sk) ∧
    (∀ sk, keyOf a.phase = some sk → keyOf s.phase = some sk ∨ base s.phase = .nsm sk) ∧
    (∀ sk, base a.phase = .nsm sk → base s.phase = .nsm sk ∨ ∃ bs, input = .draw bs)

variable {s : Session} {input : Input}

macro "advOk " h:ident : tactic => `(tactic| (
  simp only [AdvOk, pause_def, emit_def, sendFrame_def, rejectLoad_eqn, sealBeforeSleep_def, noChild_def,
    wireOf, $h:ident]
  all_goals (repeat' split)
  all_goals (try (injections; subst_vars))
  all_goals (try simp only [cls, keyOf, $h:ident])
  all_goals (try contradiction)
  all_goals (refine ⟨?_, ?_, ?_, ?_⟩)
  all_goals (try intros)
  all_goals (try subst_vars)
  all_goals first
    | rfl | (left; rfl) | (right; rfl) | (left; simp; done) | (right; simp [cls]; done) | (simp [cls]; done)
    | contradiction | (simp_all [keyOf]; done) | (left; simp_all [keyOf]; done) | (right; simp_all; done)
    | (simp_all [keyOf, base]; done) | (left; simp_all [keyOf, base]; done) | (right; simp_all [base]; done)
    | (split <;> simp_all; done)))

theorem advOk_attest (h : s.phase = .attest) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h

theorem advOk_drawing {ch n} (h : s.phase = .drawing ch n) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_nsm {sk} (h : s.phase = .nsm sk) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_load {sk} (h : s.phase = .load sk) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_creating {kw keys} (h : s.phase = .creating kw keys) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_weights {kw keys j} (h : s.phase = .weights kw keys j) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_writing {kw keys j} (h : s.phase = .writing kw keys j) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_ready {keys i} (h : s.phase = .ready keys i) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_starting {keys i} (h : s.phase = .starting keys i) : AdvOk s input (Adv s input) := by
  cases input
  case startTime t =>
    cases hd : requestDeadlines t s.lifetimeMs with
    | none => rw [ProvableZdr.Gate.Contracts.Attempt.advance_start_none h hd]; clear hd; advOk h
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [ProvableZdr.Gate.Contracts.Attempt.advance_start_some h hd]; clear hd; advOk h
  case prepareFailed t =>
    cases hd : requestDeadlines t s.lifetimeMs with
    | none => rw [ProvableZdr.Gate.Contracts.Attempt.advance_prepare_none h hd]; clear hd; advOk h
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [ProvableZdr.Gate.Contracts.Attempt.advance_prepare_some h hd]; clear hd; advOk h
  all_goals (rw [advance_def, h]; advOk h)
theorem advOk_forking {keys i x y} (h : s.phase = .forking keys i x y) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_waitingToKill {keys i x y} (h : s.phase = .waitingToKill keys i x y) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_collecting {keys i y} (h : s.phase = .collecting keys i y) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_waitingToReply {keys i y f} (h : s.phase = .waitingToReply keys i y f) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_sending {f next} (h : s.phase = .sending f next) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_truncating (h : s.phase = .truncating) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_retryTruncate (h : s.phase = .retryTruncate) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h
theorem advOk_paused (h : s.phase = .paused) : AdvOk s input (Adv s input) := by
  rw [advance_def, h]; cases input <;> advOk h

theorem advance_ok (s : Session) (input : Input) : AdvOk s input (Adv s input) := by
  cases h : s.phase with
  | attest => exact advOk_attest h
  | drawing => exact advOk_drawing h
  | nsm => exact advOk_nsm h
  | load => exact advOk_load h
  | creating => exact advOk_creating h
  | weights => exact advOk_weights h
  | writing => exact advOk_writing h
  | ready => exact advOk_ready h
  | starting => exact advOk_starting h
  | forking => exact advOk_forking h
  | waitingToKill => exact advOk_waitingToKill h
  | collecting => exact advOk_collecting h
  | waitingToReply => exact advOk_waitingToReply h
  | sending => exact advOk_sending h
  | truncating => exact advOk_truncating h
  | retryTruncate => exact advOk_retryTruncate h
  | paused => exact advOk_paused h

theorem reading_cls {p : Phase} (rd : Reading p = true) : cls p ≠ .done := by
  cases p <;> simp_all [reading_def, cls]

theorem done_step {c} (step : ClsStep .done c) : c = .done := by
  cases step <;> rfl

theorem load_step {c} (step : ClsStep .load c) : c = .load ∨ c = .done := by
  cases step
  · exact .inl rfl
  · exact .inr rfl

theorem dispatch_not_reading {t : Session} (rd : Reading t.phase = true) (f : Frame) :
    Reading (Dispatch t f).phase = false := by
  cases hp : t.phase with
  | attest => rw [dispatch_attest hp]; split <;> rfl
  | load sk => rw [dispatch_load hp]; split <;> (try split) <;> rfl
  | weights kw keys j => rw [dispatch_weights hp]; split <;> (try split) <;> rfl
  | ready keys i => rw [dispatch_ready hp]; split <;> (try split) <;> (try split) <;> rfl
  | _ => rw [hp] at rd; simp [reading_def] at rd

/-- Every dispatch ends in a phase that does not read, so draining dispatches at most one record. -/
theorem Consumes.short {s fs t} (c : Consumes s fs t) :
    (fs = [] ∧ t = s) ∨ ∃ f rest, HeadRecord s f rest ∧ fs = [f] ∧
      t = Dispatch {s with pending := rest} f := by
  cases c with
  | done => exact .inl ⟨rfl, rfl⟩
  | @next _ f rest fs t head tail =>
    cases tail with
    | done => exact .inr ⟨f, rest, head, rfl, rfl⟩
    | next head' _ =>
      have := dispatch_not_reading (t := {s with pending := rest}) head.reading f
      rw [head'.reading] at this
      cases this

/-- The parse relation: the dispatched records are the leading records of the
stream fed so far, and their parser stage matches the phase. -/
def ParseInv (W : ByteArray) (g : Option ByteArray) (s : Session) : Prop :=
  cls s.phase = .done ∨ ∃ cs, (∀ more, records (W ++ more) = cs ++ records (s.pending ++ more)) ∧
    Stage g (cls s.phase) cs

theorem parseInv_init : ParseInv .empty none ({} : Session) :=
  .inr ⟨[], fun more => by simp, fun R => rfl⟩

/-- A LOAD-class stage does not depend on the recorded key. -/
theorem stage_regauge {g g' c cs} (load : c = .load ∨ c = .done) (stage : Stage g c cs) : Stage g' c cs := by
  rcases load with rfl | rfl
  · exact stage
  · trivial

theorem step_inv {W g s} (inv : ParseInv W g s) (input : Input) :
    ParseInv (W ++ wireOf input) (keyOf s.phase <|> g) (step s input) := by
  unfold step
  generalize ha : Adv s input = a
  obtain ⟨pend, loadKey, -, -⟩ := ha ▸ advance_ok s input
  have clsStep := ha ▸ advance_cls s input
  obtain ⟨fs, t, c, res⟩ := drain_consumes (a.pending.size / 8 + 1) a
  -- The drained session is t, or t paused.
  rcases res with res | res
  rotate_left
  · left; rw [res, pause_def]; rfl
  rw [res]
  -- A session that does not read keeps its pending bytes and dispatches nothing.
  have idle : Reading a.phase = false → fs = [] ∧ t = a := by
    intro quiet
    rcases c.short with done | ⟨f, rest, head, _, _⟩
    · exact done
    · rw [head.reading] at quiet; cases quiet
  rcases inv with done | ⟨cs, records_eq, stage⟩
  · have aDone : cls a.phase = .done := done_step (done ▸ clsStep)
    have quiet : Reading a.phase = false := by
      cases r : Reading a.phase
      · rfl
      · exact absurd aDone (reading_cls r)
    obtain ⟨_, rfl⟩ := idle quiet
    exact .inl aDone
  have stageA : Stage g (cls a.phase) cs := stage_step clsStep stage
  -- The key recorded at this cut regauges only LOAD-class stages.
  have regauge : ∀ c', ClsStep (cls s.phase) c' → Stage g c' cs → Stage (keyOf s.phase <|> g) c' cs := by
    intro c' step st
    cases hk : keyOf s.phase with
    | none => simpa using st
    | some sk => exact stage_regauge (load_step (cls_of_keyOf hk ▸ step)) st
  rcases pend with pend | aDone
  rotate_left
  · have quiet : Reading a.phase = false := by
      cases r : Reading a.phase
      · rfl
      · exact absurd aDone (reading_cls r)
    obtain ⟨_, rfl⟩ := idle quiet
    exact .inl aDone
  have recA : ∀ more, records ((W ++ wireOf input) ++ more) = cs ++ records (a.pending ++ more) := by
    intro more
    rw [pend, ByteArray.append_assoc, ByteArray.append_assoc, records_eq]
  rcases c.short with ⟨rfl, rfl⟩ | ⟨f, rest, head, rfl, rfl⟩
  · exact .inr ⟨cs, by simpa using recA, regauge _ clsStep stageA⟩
  · -- One dispatched record.
    have dstage := dispatch_stage (t := {a with pending := rest}) head.reading head.lengthOk stageA
    have ghost : (keyOf a.phase <|> g) = (keyOf s.phase <|> g) := by
      cases hk : keyOf a.phase with
      | some sk =>
        have : a.phase = .load sk := by
          have rd := head.reading
          unfold keyOf at hk; split at hk <;> simp_all [reading_def]
        rw [loadKey sk this]
      | none =>
        cases hs : keyOf s.phase with
        | none => rfl
        | some sk =>
          exfalso
          rcases load_step (cls_of_keyOf hs ▸ clsStep) with l | d
          · have rd := head.reading
            cases hp : a.phase <;> simp_all [cls, keyOf, reading_def]
            all_goals (rename_i next; cases next <;> simp_all [cls, keyOf])
          · exact reading_cls head.reading d
    rcases dispatch_pending {a with pending := rest} f with same | stop
    · refine .inr ⟨cs ++ [f], fun more => ?_, ghost ▸ dstage⟩
      rw [recA, head.records more, same]; simp
    · left; rw [stop]; rfl

end ProvableZdr.Gate.Contracts.Reply
