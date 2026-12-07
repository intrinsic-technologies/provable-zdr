import ProvableZdr.Gate.Contracts.Attempt.Session

namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate

expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch as dispatch_tg_def
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.rejectLoad as rejectLoad_tg_def

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

namespace TruncGuard

/-- The two phases only a truncation result enters. -/
def RP : Phase → Bool
  | .retryTruncate | .paused => true
  | _ => false

/-- A phase that may follow a frame write: not `.retryTruncate`, not another write. -/
def NextOk : Phase → Bool
  | .retryTruncate | .sending .. => false
  | _ => true

/-- The phase after every pending frame write is `NextOk`. -/
def SNext (s : Session) : Prop := ∀ f next, s.phase = .sending f next → NextOk next = true

theorem reading_not_rp {p : Phase} (h : Reading p = true) : RP p = false ∧ NextOk p = true := by
  cases p <;> simp_all [reading_def, RP, NextOk]

theorem dispatch_guard (t : Session) (rd : Reading t.phase = true) (f : Frame) :
    RP (Dispatch t f).phase = false ∧ SNext (Dispatch t f) := by
  have ok := reading_not_rp rd
  rcases t with ⟨life, phase, pending, actions⟩
  rcases f with ⟨tag, body⟩
  try simp only at ok rd
  rw [dispatch_tg_def]
  simp only [SNext, emit_def, sendFrame_def, pause_def, rejectLoad_tg_def]
  repeat' split
  all_goals (refine ⟨?_, fun f' next' hp => ?_⟩)
  all_goals (try dsimp only at hp)
  all_goals first
    | (simp_all [RP]; done)
    | (cases hp; done)
    | (cases hp; first | (simp [NextOk]; done) | exact ok.2 | (simp_all [NextOk]; done))
    | (simp_all [RP, NextOk]; done)

theorem drain_guard : ∀ (n : Nat) (t : Session), SNext t →
    (RP t.phase = false → RP (Drain n t).phase = false) ∧ SNext (Drain n t)
  | 0, t, sn => by rw [drain_def]; exact ⟨id, sn⟩
  | n+1, t, sn => by
    by_cases rd : Reading t.phase = true
    · rw [drain_def]
      dsimp only [Id.run]
      split
      · exact ⟨id, sn⟩
      · split
        · exact ⟨fun _ => by simp [pause_def, RP], fun f next hp => by simp [pause_def] at hp⟩
        · split
          · exact ⟨id, sn⟩
          · constructor
            · intro _
              refine (drain_guard n _ ?_).1 ?_
              · refine (dispatch_guard _ ?_ _).2
                simpa using rd
              · refine (dispatch_guard _ ?_ _).1
                simpa using rd
            · refine (drain_guard n _ ?_).2
              refine (dispatch_guard _ ?_ _).2
              simpa using rd
    · rw [drain_quiet (n+1) t (by simpa using rd)]
      exact ⟨id, sn⟩

/-- The phases and send continuations available before a truncation result. -/
private def Guard (attempted : Bool) : Phase → Prop
  | .retryTruncate | .paused => attempted = true
  | .sending _ next => NextOk next = true
  | _ => True

private theorem guard_of {p : Phase} {a : Bool}
    (send : ∀ f n, p = .sending f n → NextOk n = true)
    (rp : RP p = true → a = true) : Guard a p := by
  cases p <;> first | trivial | exact rp rfl | exact send _ _ rfl

private theorem guard_send {p : Phase} {a : Bool} (g : Guard a p) :
    ∀ f n, p = .sending f n → NextOk n = true := by
  rintro f n rfl
  exact g

private theorem guard_rp {p : Phase} (g : Guard false p) : RP p = false := by
  cases p <;> first | rfl | cases g

private theorem next_guard {a : Bool} {p : Phase} (ok : NextOk p = true) (ne : p ≠ .paused) :
    Guard a p := by
  cases p <;> simp_all [Guard,NextOk]

set_option maxRecDepth 3500
set_option Elab.async false
section Transition
variable {s : Session} {input : Input} {a : Bool}

private def InputGuard (a : Bool) (x : Input) : Prop :=
  ∀ r, x = .truncateResult r → a = true

local macro "advanceGuardCase " h:ident old:ident hr:ident : tactic => `(tactic| (
  try cases ‹TruncateResult›
  try cases ‹Bool› <;> skip
  all_goals simp only [pause_def, emit_def, sendFrame_def, rejectLoad_tg_def, noChild_def,
    sealBeforeSleep_def, $h:ident]
  all_goals (repeat' split)
  all_goals (try dsimp only)
  all_goals first
    | with_reducible exact $old
    | (apply next_guard (p := _); simpa only [$h:ident, Guard, Phase.sending.injEq] using $old; assumption)
    | (change _ = true; exact $hr _ rfl)
    | (simp_all only [$h:ident, Guard, NextOk, Phase.sending.injEq, and_self, true_and, and_true]; done)
    | (simp_all [Guard,NextOk]; done)
    | (apply next_guard; simp_all [Guard]; assumption)
    | (split <;> simp_all [Guard, NextOk]; done)))

private theorem guard_attest (h : s.phase = .attest)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_drawing {challenge n} (h : s.phase = .drawing challenge n)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_nsm {sk} (h : s.phase = .nsm sk)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_load {sk} (h : s.phase = .load sk)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_creating {kw keys} (h : s.phase = .creating kw keys)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_weights {kw keys j} (h : s.phase = .weights kw keys j)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_writing {kw keys j} (h : s.phase = .writing kw keys j)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_ready {keys i} (h : s.phase = .ready keys i)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_starting {keys i} (h : s.phase = .starting keys i)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_forking {keys i k r} (h : s.phase = .forking keys i k r)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_waitingToKill {keys i k r} (h : s.phase = .waitingToKill keys i k r)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_collecting {keys i r} (h : s.phase = .collecting keys i r)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_waitingToReply {keys i r f} (h : s.phase = .waitingToReply keys i r f)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_sending {f next} (h : s.phase = .sending f next)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_truncating (h : s.phase = .truncating)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_retryTruncate (h : s.phase = .retryTruncate)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_paused (h : s.phase = .paused)
    (old : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  rw [advance_def, h]
  cases input <;> advanceGuardCase h old hr

private theorem guard_advance (s : Session) (input : Input) (a : Bool)
    (g : Guard a s.phase) (hr : InputGuard a input) : Guard a (Advance s input).phase := by
  cases h : s.phase with
  | attest => exact guard_attest h g hr
  | drawing => exact guard_drawing h g hr
  | nsm => exact guard_nsm h g hr
  | load => exact guard_load h g hr
  | creating => exact guard_creating h g hr
  | weights => exact guard_weights h g hr
  | writing => exact guard_writing h g hr
  | ready => exact guard_ready h g hr
  | starting => exact guard_starting h g hr
  | forking => exact guard_forking h g hr
  | waitingToKill => exact guard_waitingToKill h g hr
  | collecting => exact guard_collecting h g hr
  | waitingToReply => exact guard_waitingToReply h g hr
  | sending => exact guard_sending h g hr
  | truncating => exact guard_truncating h g hr
  | retryTruncate => exact guard_retryTruncate h g hr
  | paused => exact guard_paused h g hr

end Transition

theorem advance_guard (s : Session) (x : Input) (sn : SNext s) :
    ((∀ r, x ≠ .truncateResult r) → RP s.phase = false → RP (Advance s x).phase = false) ∧
      SNext (Advance s x) := by
  refine ⟨fun hx hs => guard_rp (guard_advance _ _ false (guard_of sn ?_) ?_), ?_⟩
  · simp [hs]
  · exact fun r eq => (hx r eq).elim
  · exact guard_send (guard_advance _ _ true (guard_of sn (fun _ => rfl)) (fun _ _ => rfl))

theorem step_guard (s : Session) (x : Input) (sn : SNext s) :
    ((∀ r, x ≠ .truncateResult r) → RP s.phase = false → RP (step s x).phase = false) ∧
      SNext (step s x) := by
  have a := advance_guard s x sn
  have d := drain_guard ((Advance s x).pending.size / 8 + 1) (Advance s x) a.2
  refine ⟨fun hx hs => ?_, ?_⟩
  · have r := d.1 (a.1 hx hs)
    first | exact r | simpa [step] using r
  · first | exact d.2 | simpa [step] using d.2

theorem snext_empty : SNext ({} : Session) := by
  intro f next hp
  simp at hp

end TruncGuard

end ProvableZdr.Gate.Contracts.Attempt
