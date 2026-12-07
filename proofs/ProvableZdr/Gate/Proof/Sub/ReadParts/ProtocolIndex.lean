import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Contracts.Attempt.Observe
import ProvableZdr.Gate.Contracts.Reply.SessionParse

/-!
# The monitor's ready index

`monitorReadyIndex : MonitorReadyIndex`. With no attempt active, a `.ready k i`
phase has `i` equal to the number of attempts started.

This holds for every trace, valid or not: the property depends only on the
session phase, the active index and the number of attempts. `phaseIndex` gives
the attempt count each phase implies (`0` before READY, `i` at `.ready _ i`,
`i + 1` while request `i` runs). `AllowsActive` lists the phases in which an
attempt can be active. `feed` pushes an attempt only at a STARTING phase
whose index matches, and a sealed reply (`0x82`, `sealRep_kind`) clears the
active attempt when it has been sent.
-/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_active modifyAttempt_session advance_def pause_def emit_def sendFrame_def reading_def
  drain_def sealBeforeSleep_def noChild_def sealRep_kind inv_bind_forIn inv_ite inv_pure inv_have
  inv_have_jp0 inv_have_jp1)
open ProvableZdr.Gate.Contracts.Reply (dispatch_attest dispatch_load dispatch_weights dispatch_ready)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- Phases in which a request attempt can be active. -/
def AllowsActive : Phase → Prop
  | .starting .. | .forking .. | .waitingToKill .. | .collecting .. => True
  | .waitingToReply _ _ _ f => f.kind = 0x82
  | .sending f _ => f.kind = 0x82
  | .truncating | .retryTruncate | .paused => True
  | _ => False

/-- The number of attempts a phase implies. -/
def phaseIndex : Phase → Option Nat
  | .attest | .drawing .. | .nsm .. | .load .. | .creating .. | .weights .. | .writing .. => some 0
  | .ready _ i => some i
  | .starting _ i => some (i + 1)
  | .forking _ i _ _ => some (i + 1)
  | .waitingToKill _ i _ _ => some (i + 1)
  | .collecting _ i _ => some (i + 1)
  | .waitingToReply _ i _ _ => some (i + 1)
  | .sending _ next => phaseIndex next
  | .truncating | .retryTruncate | .paused => none

/-- The index invariant at a monitor boundary. -/
structure IndexOk (act : Option Nat) (n : Nat) (p : Phase) : Prop where
  allows : act.isSome → AllowsActive p
  index : ∀ m, phaseIndex p = some m → m = n

/-- Inside one `feed`, before the push: a freshly dispatched request at index `n`. -/
structure IndexMid (act : Option Nat) (n : Nat) (p : Phase) : Prop where
  allows : act.isSome → AllowsActive p
  index : ∀ m, phaseIndex p = some m → m = n ∨ (act = none ∧ ∃ k, p = .starting k n)

theorem IndexOk.mid {act n p} (h : IndexOk act n p) : IndexMid act n p :=
  ⟨h.allows, fun m eq => .inl (h.index m eq)⟩

/-- The active index after the frame-completion bookkeeping of `feed`. -/
def activeAfter (p : Phase) (input : Input) (act : Option Nat) : Option Nat :=
  match p, input with
  | .sending f _, .sent _ => if f.kind = 0x82 then none else act
  | _, _ => act

/-! ### Session level -/

theorem not_allows_of_reading {p : Phase} (rd : Reading p = true) : ¬AllowsActive p := by
  cases p <;> simp_all [reading_def, AllowsActive]

theorem dispatch_mid {t : Session} {n : Nat} (rd : Reading t.phase = true)
    (old : IndexMid none n t.phase) (f : Frame) : IndexMid none n (Dispatch t f).phase := by
  refine ⟨by simp, ?_⟩
  have idx := old.index
  cases hp : t.phase with
  | attest =>
    rw [hp] at idx
    have zero : 0 = n := by
      rcases idx 0 rfl with h | ⟨_, k, h⟩
      · exact h
      · cases h
    rw [dispatch_attest hp]
    split <;> simp [phaseIndex, zero]
  | load sk =>
    rw [hp] at idx
    have zero : 0 = n := by
      rcases idx 0 rfl with h | ⟨_, k, h⟩
      · exact h
      · cases h
    rw [dispatch_load hp]
    split
    · split <;> simp [phaseIndex, zero]
    · simp [phaseIndex, zero]
  | weights kw keys j =>
    rw [hp] at idx
    have zero : 0 = n := by
      rcases idx 0 rfl with h | ⟨_, k, h⟩
      · exact h
      · cases h
    rw [dispatch_weights hp]
    split
    · split <;> simp [phaseIndex, zero]
    · simp [phaseIndex, zero]
  | ready keys i =>
    rw [hp] at idx
    have eq : i = n := by
      rcases idx i rfl with h | ⟨_, k, h⟩
      · exact h
      · cases h
    subst eq
    rw [dispatch_ready hp]
    split
    · split
      · intro m h; simp only [phaseIndex, Option.some.injEq] at h; exact .inl h.symm
      · intro m h; simp only [phaseIndex, Option.some.injEq] at h; exact .inr ⟨rfl, keys, rfl⟩
    · split
      · intro m h; simp [phaseIndex] at h
      · intro m h; simp only [phaseIndex, Option.some.injEq] at h; exact .inl h.symm
  | _ => rw [hp] at rd; simp [reading_def] at rd

theorem drain_mid {act : Option Nat} {n : Nat} :
    ∀ (fuel : Nat) (t : Session), IndexMid act n t.phase → IndexMid act n (Drain fuel t).phase := by
  intro fuel
  induction fuel with
  | zero => intro t h; rw [drain_def]; exact h
  | succ fuel ih =>
    intro t h
    rw [drain_def]
    dsimp only [Id.run, pure, bind]
    by_cases cond : (!Reading t.phase || decide (t.pending.size < 8)) = true
    · rw [ite_eq_left cond]; exact h
    · rw [ite_eq_right cond]
      have rd : Reading t.phase = true := by
        cases r : Reading t.phase
        · simp [r] at cond
        · rfl
      have none : act = none := by
        cases act with
        | none => rfl
        | some j => exact ((not_allows_of_reading rd) (h.allows rfl)).elim
      subst none
      split
      · simp only [pause_def]
        exact ⟨by simp, fun m hm => by cases hm⟩
      · split
        · exact h
        · apply ih
          apply dispatch_mid
          · exact rd
          · exact h


theorem IndexOk.keep {act n p p'} (old : IndexOk act n p) (hi : phaseIndex p' = phaseIndex p)
    (ha : AllowsActive p → AllowsActive p') : IndexOk act n p' :=
  ⟨fun some => ha (old.allows some), fun m e => old.index m (hi ▸ e)⟩

theorem IndexOk.terminal {act n p'} (hi : phaseIndex p' = none) (ha : AllowsActive p') : IndexOk act n p' :=
  ⟨fun _ => ha, fun m e => by rw [hi] at e; cases e⟩

theorem IndexOk.noIndex {act n p p'} (old : IndexOk act n p) (hi : phaseIndex p' = none)
    (ha : AllowsActive p → AllowsActive p') : IndexOk act n p' :=
  ⟨fun some => ha (old.allows some), fun m e => by rw [hi] at e; cases e⟩

/-- Completing a frame write: the next phase has the frame's index. A sealed reply
clears the active attempt; any other frame was sent with none active. -/
theorem IndexOk.sent {act n f next} (old : IndexOk act n (.sending f next)) :
    IndexOk (if f.kind = 0x82 then none else act) n next := by
  split
  · exact ⟨by simp, old.index⟩
  · rename_i kind
    refine ⟨fun some => (kind (old.allows some)).elim, old.index⟩

open Lean Meta Elab Tactic in
/-- Run `cases` on every equation between `Phase` or `Input` constructor applications:
an impossible branch of an overlapping match closes, a possible one unifies its fields. -/
elab "phase_eqs" : tactic => do
  let rec go (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => return
    | fuel + 1 =>
      let g ← getMainGoal
      let found ← g.withContext do
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          let some (α, l, r) := ty.eq? | continue
          unless α.isConstOf ``ProvableZdr.Spec.Gate.Phase || α.isConstOf ``ProvableZdr.Spec.Gate.Input do continue
          unless (← isConstructorApp l) && (← isConstructorApp r) do continue
          let saved ← saveState
          try
            let subgoals ← g.cases d.fvarId
            match subgoals.toList with
            | [] => replaceMainGoal []; return some true
            | [sg] => replaceMainGoal [sg.mvarId]; return some false
            | _ => saved.restore
          catch _ => saved.restore
        return none
      match found with
      | some true => return
      | some false => go fuel
      | none => return
  go 64

/-- Completing a sealed reply's write leaves no attempt active. -/
theorem IndexOk.sentReply {act n f next} (old : IndexOk act n (.sending f next)) : IndexOk none n next :=
  ⟨by simp, old.index⟩

/-- With no attempt active the phase constraint is vacuous. -/
theorem IndexOk.clear {act n p} (old : IndexOk act n p) : IndexOk none n p :=
  ⟨by simp, old.index⟩

/-- Any other frame was written with no attempt active. -/
theorem IndexOk.sentOther {act n f next} (old : IndexOk act n (.sending f next)) (kind : ¬f.kind = 0x82) :
    IndexOk act n next :=
  ⟨fun some => (kind (old.allows some)).elim, old.index⟩

macro "adv_leaf " old:ident : tactic => `(tactic| first
  | exact $old
  | exact IndexOk.terminal rfl trivial
  | exact IndexOk.keep $old rfl (fun h => h)
  | exact IndexOk.keep $old rfl (fun _ => trivial)
  | exact IndexOk.noIndex $old rfl (fun h => h)
  | exact IndexOk.keep $old rfl (fun _ => sealRep_kind ‹_›)
  | exact IndexOk.sent $old
  | exact IndexOk.sentReply $old
  | exact IndexOk.sentOther $old ‹_›
  | exact IndexOk.terminal rfl rfl
  | exact IndexOk.terminal rfl (sealRep_kind ‹_›)
  | exact IndexOk.keep $old rfl (fun h => False.elim h)
  | exact IndexOk.noIndex $old rfl (fun h => False.elim h)
  | exact IndexOk.clear $old)

set_option maxHeartbeats 4000000 in
theorem advance_ok {act n} {s : Session} {input : Input} (old : IndexOk act n s.phase) :
    IndexOk (activeAfter s.phase input act) n (Advance s input).phase := by
  revert old
  rw [advance_def]
  cases hp : s.phase <;> cases input <;> intro old <;>
    simp only [activeAfter, pause_def, emit_def, sendFrame_def, sealBeforeSleep_def, noChild_def,
      ProvableZdr.Gate.Contracts.Reply.rejectLoad_eqn, hp]
  all_goals (repeat' split)
  all_goals (try rw [hp])
  all_goals (try phase_eqs)
  all_goals adv_leaf old

end ProvableZdr.Gate.Proof.ReadParts
