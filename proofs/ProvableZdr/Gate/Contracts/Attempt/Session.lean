import ProvableZdr.Gate.Contracts.Attempt.Clock
import ProvableZdr.Spec.Gate.Observation

/-! Session transitions while a request attempt is active (SPEC §5.2).

`PhaseOk p q` records what the monitor has already observed of the active attempt `q` when the
session is in phase `p`. Each step of the reference session keeps it, given the input-specific
facts in `InputFits`. These facts are exactly the guards under which the monitor feeds the input. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate

expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.emit as emit_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause as pause_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.sendFrame as sendFrame_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading as reading_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain as drain_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.sealBeforeSleep as sealBeforeSleep_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.noChild as noChild_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance as advance_def

set_option quotPrecheck false
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

/-- Pipes allocated and the engine's input closed before the start-time sample. -/
def Pre (q : Attempt) : Prop := 2 ≤ q.pipes.size ∧ q.inputClosed = true

/-- What the monitor recorded once the engine's output was drained (SPEC §5.2 steps 4–5). -/
def Full (q : Attempt) : Prop :=
  Pre q ∧ q.killSleep = true ∧ q.cleanupNeeded = false ∧ q.waited.isSome = true ∧ q.drained = true ∧
    q.marker.isSome = true ∧ (q.kill = some 0 ∨ q.kill = some (-3))

/-- Full, and the release deadline has been slept through. -/
def Post (q : Attempt) : Prop := Full q ∧ q.releaseSleep = true

def NextOk : Phase → Prop
  | .ready .. | .paused => True
  | _ => False

def PhaseOk : Phase → Attempt → Prop
  | .starting .., q => q.child = none ∧ q.cleanupNeeded = false ∧ q.emittedReply = none
  | .forking .., q => Pre q ∧ q.cleanupNeeded = false ∧ q.emittedReply = none
  | .waitingToKill .., q => q.child.isSome = true ∧ Pre q ∧ q.cleanupNeeded = false ∧ q.emittedReply = none
  | .collecting .., q => q.child.isSome = true ∧ Pre q ∧ q.killSleep = true ∧ q.cleanupNeeded = false ∧
      q.emittedReply = none
  | .waitingToReply _ _ _ f, q => f.kind = 0x82 ∧ q.emittedReply = none ∧ (q.child.isSome = true → Full q) ∧
      (q.child = none → q.parentFailed = true)
  | .sending f next, q => f.kind = 0x82 ∧ NextOk next ∧ (q.child.isSome = true → Post q) ∧
      (q.child = none → q.releaseSleep = true ∧ q.parentFailed = true)
  | .truncating, _ | .retryTruncate, _ | .paused, _ => True
  | _, _ => False

/-- The monitor's guards at the points where it feeds these inputs. -/
def InputFits : Phase → Input → Attempt → Prop
  | .starting .., .startTime _, q => Pre q
  | .starting .., .prepareFailed _, q => q.parentFailed = true
  | .forking .., .forkResult false, q => q.child = none ∧ q.parentFailed = true
  | .forking .., .forkResult true, q => q.child.isSome = true
  | .waitingToKill .., .wake _, q => q.killSleep = true
  | .collecting .., .engine .., q => q.waited.isSome = true ∧ q.drained = true ∧ q.marker.isSome = true ∧
      (q.kill = some 0 ∨ q.kill = some (-3))
  | .waitingToReply .., .wake _, q => q.releaseSleep = true
  | _, _, _ => True

theorem sealRep_kind {k : Keys} {i : Nat} {m : ByteArray} {f : Frame} (h : sealRep k i m = some f) :
    f.kind = 0x82 := by
  unfold sealRep at h
  cases g : Hpke.gcmSeal k.rep (nonce 0 i) repAAD m <;>
    simp_all [guard, Option.bind_eq_some_iff, Option.pure_def]
  obtain ⟨_, rfl⟩ := h
  rfl

theorem drain_quiet (n : Nat) (s : Session) (h : Reading s.phase = false) : Drain n s = s := by
  cases n with
  | zero => rw [drain_def]
  | succ n => rw [drain_def]; simp [h]

theorem step_eq_advance (s : Session) (input : Input) (h : Reading (Advance s input).phase = false) :
    step s input = Advance s input := by
  unfold step
  exact drain_quiet _ _ h

local notation "SealBeforeSleep" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.sealBeforeSleep
local notation "NoChild" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.noChild

theorem sealBeforeSleep_ok {s : Session} {k : Keys} {i r : Nat} {e : Ending} {o : ByteArray} {q : Attempt}
    (h : q.emittedReply = none ∧ (q.child.isSome = true → Full q) ∧ (q.child = none → q.parentFailed = true)) :
    PhaseOk (SealBeforeSleep s k i r e o).phase q ∧ Reading (SealBeforeSleep s k i r e o).phase = false := by
  rw [sealBeforeSleep_def]
  cases sealed : sealRep k i (frameOf e o) with
  | none => simp [pause_def, PhaseOk, reading_def]
  | some f =>
    simp only [emit_def, PhaseOk, reading_def, sealRep_kind sealed, h.1, true_and, and_true]
    exact h.2

theorem noChild_ok {s : Session} {k : Keys} {i r : Nat} {q : Attempt}
    (h : q.child = none ∧ q.emittedReply = none ∧ q.parentFailed = true) :
    PhaseOk (NoChild s k i r).phase q ∧ Reading (NoChild s k i r).phase = false := by
  rw [noChild_def]
  exact sealBeforeSleep_ok ⟨h.2.1, by simp [h.1], fun _ => h.2.2⟩

section
variable {s : Session} {q : Attempt} {input : Input}

/-- Results that keep the phase or pause. The session stays a record variable: reducing
`advance` on a literal record lets the kernel unfold `requestDeadlines`. -/
macro "phase_rest" h:ident : tactic => `(tactic|
  (simp only [pause_def, emit_def, PhaseOk, reading_def, $h:ident, and_true, and_self]; try assumption))

theorem advance_starting {k : Keys} {i : Nat} (h : s.phase = .starting k i) (ok : PhaseOk (.starting k i) q)
    (fits : InputFits (.starting k i) input q) :
    PhaseOk (Advance s input).phase q ∧ Reading (Advance s input).phase = false := by
  simp only [PhaseOk] at ok
  cases input
  case startTime t =>
    simp only [InputFits] at fits
    cases hd : requestDeadlines t s.lifetimeMs with
    | none =>
      rw [advance_start_none h hd]
      simp only [pause_def, PhaseOk, reading_def, and_self]
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [advance_start_some h hd]
      simp only [emit_def, PhaseOk, reading_def, and_true]
      exact ⟨fits, ok.2.1, ok.2.2⟩
  case prepareFailed t =>
    simp only [InputFits] at fits
    cases hd : requestDeadlines t s.lifetimeMs with
    | none =>
      rw [advance_prepare_none h hd]
      simp only [pause_def, PhaseOk, reading_def, and_self]
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [advance_prepare_some h hd]
      exact noChild_ok ⟨ok.1, ok.2.2, fits⟩
  all_goals (rw [advance_def, h]; phase_rest h)

theorem advance_forking {k : Keys} {i x y : Nat} (h : s.phase = .forking k i x y)
    (ok : PhaseOk (.forking k i x y) q) (fits : InputFits (.forking k i x y) input q) :
    PhaseOk (Advance s input).phase q ∧ Reading (Advance s input).phase = false := by
  simp only [PhaseOk] at ok
  rw [advance_def, h]
  cases input
  case forkResult r =>
    simp only [InputFits] at fits
    cases r
    · simp only []
      exact noChild_ok ⟨fits.1, ok.2.2, fits.2⟩
    · simp only [emit_def, PhaseOk, reading_def, and_true]; exact ⟨fits, ok⟩
  all_goals phase_rest h

theorem advance_waitingToKill {k : Keys} {i x y : Nat} (h : s.phase = .waitingToKill k i x y)
    (ok : PhaseOk (.waitingToKill k i x y) q) (fits : InputFits (.waitingToKill k i x y) input q) :
    PhaseOk (Advance s input).phase q ∧ Reading (Advance s input).phase = false := by
  simp only [PhaseOk] at ok
  rw [advance_def, h]
  cases input
  case wake now =>
    simp only [InputFits] at fits
    simp only []
    by_cases early : now < x
    · simp only [early, ite_true, PhaseOk, reading_def, h, and_true]; exact ok
    · simp only [early, ite_false, emit_def, PhaseOk, reading_def, and_true]
      exact ⟨ok.1, ok.2.1, fits, ok.2.2.1, ok.2.2.2⟩
  all_goals phase_rest h

theorem advance_collecting {k : Keys} {i y : Nat} (h : s.phase = .collecting k i y)
    (ok : PhaseOk (.collecting k i y) q) (fits : InputFits (.collecting k i y) input q) :
    PhaseOk (Advance s input).phase q ∧ Reading (Advance s input).phase = false := by
  simp only [PhaseOk] at ok
  rw [advance_def, h]
  cases input
  case engine st m o =>
    simp only [InputFits] at fits
    simp only []
    exact sealBeforeSleep_ok ⟨ok.2.2.2.2, fun _ =>
      ⟨ok.2.1, ok.2.2.1, ok.2.2.2.1, fits.1, fits.2.1, fits.2.2.1, fits.2.2.2⟩,
      fun none => by simp [none] at ok⟩
  all_goals phase_rest h

theorem advance_waitingToReply {k : Keys} {i y : Nat} {f : Frame} (h : s.phase = .waitingToReply k i y f)
    (ok : PhaseOk (.waitingToReply k i y f) q) (fits : InputFits (.waitingToReply k i y f) input q) :
    PhaseOk (Advance s input).phase q ∧ Reading (Advance s input).phase = false := by
  simp only [PhaseOk] at ok
  rw [advance_def, h]
  cases input
  case wake now =>
    simp only [InputFits] at fits
    simp only []
    by_cases early : now < y
    · simp only [early, ite_true, PhaseOk, reading_def, h, and_true]; exact ok
    · simp only [early, ite_false, sendFrame_def, emit_def, PhaseOk, reading_def, and_true]
      refine ⟨ok.1, ?_, fun c => ⟨ok.2.2.1 c, fits⟩, fun c => ⟨fits, ok.2.2.2 c⟩⟩
      split <;> trivial
  all_goals phase_rest h

theorem advance_sending {f : Frame} {n : Phase} (h : s.phase = .sending f n) (ok : PhaseOk (.sending f n) q)
    (notSent : ∀ c, input ≠ .sent c) :
    PhaseOk (Advance s input).phase q ∧ Reading (Advance s input).phase = false := by
  simp only [PhaseOk] at ok
  rw [advance_def, h]
  cases input
  case sent c => exact (notSent c rfl).elim
  all_goals phase_rest h

theorem advance_terminal (h : s.phase = .truncating ∨ s.phase = .retryTruncate ∨ s.phase = .paused) :
    PhaseOk (Advance s input).phase q ∧ Reading (Advance s input).phase = false := by
  rw [advance_def]
  rcases h with h | h | h <;> rw [h] <;> cases input
  case inl.truncateResult r => cases r <;> simp only [emit_def, PhaseOk, reading_def, and_self]
  case inr.inl.retryWake => simp only [emit_def, PhaseOk, reading_def, and_self]
  all_goals phase_rest h

end

/-- One session step from an attempt phase, other than the completion of a frame write. -/
theorem advance_phaseOk {s : Session} {input : Input} {q : Attempt}
    (ok : PhaseOk s.phase q) (fits : InputFits s.phase input q)
    (notSent : ∀ f n c, s.phase = .sending f n → input ≠ .sent c) :
    PhaseOk (Advance s input).phase q ∧ Reading (Advance s input).phase = false := by
  cases h : s.phase <;> rw [h] at ok fits
  case starting => exact advance_starting h ok fits
  case forking => exact advance_forking h ok fits
  case waitingToKill => exact advance_waitingToKill h ok fits
  case collecting => exact advance_collecting h ok fits
  case waitingToReply => exact advance_waitingToReply h ok fits
  case sending f n => exact advance_sending h ok (fun c => notSent f n c h)
  case truncating => exact advance_terminal (.inl h)
  case retryTruncate => exact advance_terminal (.inr (.inl h))
  case paused => exact advance_terminal (.inr (.inr h))
  all_goals simp only [PhaseOk] at ok


end ProvableZdr.Gate.Contracts.Attempt
