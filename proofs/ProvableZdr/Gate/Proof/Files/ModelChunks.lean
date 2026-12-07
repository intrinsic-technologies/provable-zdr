import ProvableZdr.Gate.Proof.Files.ModelBytes
import ProvableZdr.Gate.Contracts.Reply.SessionStep
import ProvableZdr.Gate.Contracts.Launch.Inputs

/-! # The session's chunk requests across one step

A session step keeps the requested chunks, except that reading a WEIGHTS record in a
`weights` phase appends its plaintext and enters the `writing` phase of the same index.
Only a successful file result leaves `creating` or `writing` for the next stage. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Reply (Cls cls rejectLoad_eqn dispatch_eqn drain_consumes Consumes HeadRecord)
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def
  sealBeforeSleep_def noChild_def)

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Pause" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause

/-- The part of the phase class that the model file depends on. -/
inductive Stage where
  | pre
  | weights (j : Nat)
  | writing (j : Nat)
  | loaded
  | done
  deriving DecidableEq

def Stage.of : Cls → Stage
  | .attest | .attested | .load | .creating .. => .pre
  | .weights _ _ j => .weights j
  | .writing _ _ j => .writing j
  | .ready .. | .serving .. => .loaded
  | .done => .done

/-- The stage of a session. -/
abbrev stage (s : Session) : Stage := Stage.of (cls s.phase)

/-- One step without a successful file result: the session ends, keeps its stage and
chunks, or reads the next chunk in a `weights` phase. -/
def GenS (s t : Session) : Prop :=
  stage t = .done ∨ (stage t = stage s ∧ writtenChunks t = writtenChunks s) ∨
    ∃ j plain, stage s = .weights j ∧ stage t = .writing j ∧
      writtenChunks t = writtenChunks s ++ [plain] ∧ plain.size = chunkSize j

theorem GenS.refl (s : Session) : GenS s s := .inr (.inl ⟨rfl, rfl⟩)

theorem GenS.trans {s t u : Session} (a : GenS s t) (b : GenS t u) : GenS s u := by
  rcases b with done | ⟨same, chunks⟩ | ⟨j, plain, from_, to, chunks, size⟩
  · exact .inl done
  · rcases a with done | ⟨same', chunks'⟩ | ⟨j, plain, from_, to, chunks', size⟩
    · exact .inl (same.trans done)
    · exact .inr (.inl ⟨same.trans same', chunks.trans chunks'⟩)
    · exact .inr (.inr ⟨j, plain, from_, same.trans to, chunks.trans chunks', size⟩)
  · rcases a with done | ⟨same', chunks'⟩ | ⟨j', plain', from', to', chunks', size'⟩
    · rw [done] at from_; cases from_
    · exact .inr (.inr ⟨j, plain, same'.symm.trans from_, to, chunks' ▸ chunks, size⟩)
    · rw [to'] at from_; cases from_

/-! ## `advance` -/

section Advance
variable {s : Session} {input : Input}

/-- `advance` never requests a chunk. -/
theorem advance_chunks (s : Session) (input : Input) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def]
  simp only [pause_def, emit_def, sendFrame_def, rejectLoad_eqn, sealBeforeSleep_def, noChild_def]
  repeat' split
  all_goals simp [writtenChunks]

/-- The stage tactic for one phase of `advance`, after the input is fixed. -/
local macro "advStage " h:ident g:ident : tactic => `(tactic| (
  simp only [pause_def, emit_def, sendFrame_def, rejectLoad_eqn, sealBeforeSleep_def, noChild_def,
    $h:ident]
  all_goals (repeat' split)
  all_goals (try (injections; subst_vars))
  all_goals (try contradiction)
  all_goals (try (exfalso; exact $g rfl))
  all_goals (try simp only [stage, cls, Stage.of, $h:ident])
  all_goals first
    | (left; rfl) | (right; rfl)
    | (simp_all [stage, cls, Stage.of]; done)))

/-- Without a successful file result, `advance` ends the session or keeps its stage. -/
theorem advance_stage (s : Session) (input : Input) (generic : input ≠ .fileResult true) :
    stage (Adv s input) = .done ∨ stage (Adv s input) = stage s := by
  cases h : s.phase with
  | starting keys i =>
    cases input
    case startTime t =>
      cases hd : requestDeadlines t s.lifetimeMs with
      | none => rw [ProvableZdr.Gate.Contracts.Attempt.advance_start_none h hd]; clear hd; advStage h generic
      | some p =>
        obtain ⟨x, y⟩ := p
        rw [ProvableZdr.Gate.Contracts.Attempt.advance_start_some h hd]; clear hd; advStage h generic
    case prepareFailed t =>
      cases hd : requestDeadlines t s.lifetimeMs with
      | none => rw [ProvableZdr.Gate.Contracts.Attempt.advance_prepare_none h hd]; clear hd; advStage h generic
      | some p =>
        obtain ⟨x, y⟩ := p
        rw [ProvableZdr.Gate.Contracts.Attempt.advance_prepare_some h hd]; clear hd; advStage h generic
    all_goals (rw [advance_def, h]; advStage h generic)
  | _ => rw [advance_def, h]; cases input <;> advStage h generic

/-- The creating open's success moves to the first `weights` phase. -/
theorem advance_created {kw keys} (h : s.phase = .creating kw keys) :
    Adv s (.fileResult true) = {s with phase := .weights kw keys 0} := by
  rw [advance_def, h]

/-- A complete chunk moves to the next `weights` phase, or after the last one to a loaded
phase (or to the end, when the READY record cannot be sealed). -/
theorem advance_written {kw keys j} (h : s.phase = .writing kw keys j) :
    (j + 1 < chunkCount → Adv s (.fileResult true) = {s with phase := .weights kw keys (j+1)}) ∧
    (¬ j + 1 < chunkCount → stage (Adv s (.fileResult true)) = .loaded ∨
      stage (Adv s (.fileResult true)) = .done) := by
  refine ⟨fun lt => ?_, fun ge => ?_⟩
  · rw [advance_def, h]; simp only [lt, ite_true]
  · rw [advance_def, h]
    simp only [ge, ite_false, sendFrame_def, rejectLoad_eqn, emit_def, stage]
    split <;> simp [cls, Stage.of]

end Advance

/-! ## `dispatch`, `drain` and `step` -/

/-- A dispatched record ends the session, keeps the stage and chunks, or is the next chunk
of a `weights` phase. -/
theorem dispatch_chunks (u : Session) (f : Frame) (rd : Reading u.phase = true) :
    GenS u (Dispatch u f) := by
  rcases u with ⟨life, phase, pending, actions⟩
  rcases f with ⟨tag, body⟩
  cases phase with
  | weights kw keys j =>
    by_cases three : tag = 3
    · subst tag
      rw [dispatch_eqn]
      cases opened : openChunk kw j body with
      | none =>
        left
        simp [opened, rejectLoad_eqn, sendFrame_def, emit_def, stage, cls, Stage.of]
      | some plain =>
        right; right
        refine ⟨j, plain, rfl, ?_, ?_, ProvableZdr.Gate.Proof.open_chunk_size opened⟩
        · simp [opened, emit_def, stage, cls, Stage.of]
        · simp [opened, emit_def, writtenChunks]
    · right; left
      rw [dispatch_eqn]
      simp only [three]
      split <;> simp_all [sendFrame_def, emit_def, stage, cls, Stage.of, writtenChunks]
  | attest =>
    right; left
    rw [dispatch_eqn]
    split <;> simp_all [sendFrame_def, emit_def, stage, cls, Stage.of, writtenChunks]
  | load sk =>
    rw [dispatch_eqn]
    repeat' split
    all_goals first
      | (left; simp_all [sendFrame_def, emit_def, pause_def, rejectLoad_eqn, stage, cls, Stage.of]; done)
      | (right; left; simp_all [sendFrame_def, emit_def, pause_def, rejectLoad_eqn, stage, cls, Stage.of,
          writtenChunks]; done)
  | ready keys i =>
    rw [dispatch_eqn]
    repeat' split
    all_goals first
      | (left; simp_all [sendFrame_def, emit_def, pause_def, rejectLoad_eqn, stage, cls, Stage.of]; done)
      | (right; left; simp_all [sendFrame_def, emit_def, pause_def, rejectLoad_eqn, stage, cls, Stage.of,
          writtenChunks]; done)
  | _ => simp [reading_def] at rd

/-- Draining ends the session, keeps the stage and chunks, or reads the next chunk. -/
theorem drain_chunks (fuel : Nat) (a : Session) : GenS a (Drain fuel a) := by
  obtain ⟨fs, t, consumed, result⟩ := drain_consumes fuel a
  have reached : GenS a t := by
    rcases consumed.short with ⟨_, rfl⟩ | ⟨f, rest, head, _, rfl⟩
    · exact GenS.refl _
    · exact dispatch_chunks {a with pending := rest} f head.reading
  rcases result with same | paused
  · rw [same]; exact reached
  · rw [paused]; left; rw [pause_def]; rfl

/-- A step without a successful file result. -/
theorem step_gen (s : Session) (input : Input) (generic : input ≠ .fileResult true) :
    GenS s (step s input) := by
  have adv : GenS s (Adv s input) := by
    rcases advance_stage s input generic with done | same
    · exact .inl done
    · exact .inr (.inl ⟨same, advance_chunks s input⟩)
  exact adv.trans (drain_chunks _ _)

/-- The step after the creating open's success: the first `weights` phase, or already the
first chunk. -/
theorem step_created {s : Session} {kw keys} (h : s.phase = .creating kw keys) :
    stage (step s (.fileResult true)) = .done ∨
    (stage (step s (.fileResult true)) = .weights 0 ∧
      writtenChunks (step s (.fileResult true)) = writtenChunks s) ∨
    ∃ plain, stage (step s (.fileResult true)) = .writing 0 ∧
      writtenChunks (step s (.fileResult true)) = writtenChunks s ++ [plain] ∧
      plain.size = chunkSize 0 := by
  have chunks := advance_chunks s (.fileResult true)
  have at0 : stage (Adv s (.fileResult true)) = .weights 0 := by rw [advance_created h]; rfl
  rcases drain_chunks ((Adv s (.fileResult true)).pending.size / 8 + 1) (Adv s (.fileResult true)) with
    done | ⟨same, kept⟩ | ⟨j, plain, from_, to, grown, size⟩
  · exact .inl done
  · exact .inr (.inl ⟨same.trans at0, kept.trans chunks⟩)
  · rw [at0] at from_
    cases from_
    exact .inr (.inr ⟨plain, to, chunks ▸ grown, size⟩)

/-- The step after a complete chunk that is not the last. -/
theorem step_written {s : Session} {kw keys j} (h : s.phase = .writing kw keys j)
    (more : j + 1 < chunkCount) :
    stage (step s (.fileResult true)) = .done ∨
    (stage (step s (.fileResult true)) = .weights (j+1) ∧
      writtenChunks (step s (.fileResult true)) = writtenChunks s) ∨
    ∃ plain, stage (step s (.fileResult true)) = .writing (j+1) ∧
      writtenChunks (step s (.fileResult true)) = writtenChunks s ++ [plain] ∧
      plain.size = chunkSize (j+1) := by
  have chunks := advance_chunks s (.fileResult true)
  have next : stage (Adv s (.fileResult true)) = .weights (j+1) := by
    rw [(advance_written h).1 more]; rfl
  rcases drain_chunks ((Adv s (.fileResult true)).pending.size / 8 + 1) (Adv s (.fileResult true)) with
    done | ⟨same, kept⟩ | ⟨i, plain, from_, to, grown, size⟩
  · exact .inl done
  · exact .inr (.inl ⟨same.trans next, kept.trans chunks⟩)
  · rw [next] at from_
    cases from_
    exact .inr (.inr ⟨plain, to, chunks ▸ grown, size⟩)

/-- The step after the last chunk is closed. -/
theorem step_closed {s : Session} {kw keys j} (h : s.phase = .writing kw keys j)
    (last : ¬ j + 1 < chunkCount) :
    stage (step s (.fileResult true)) = .done ∨
    (stage (step s (.fileResult true)) = .loaded ∧
      writtenChunks (step s (.fileResult true)) = writtenChunks s) := by
  have chunks := advance_chunks s (.fileResult true)
  rcases drain_chunks ((Adv s (.fileResult true)).pending.size / 8 + 1) (Adv s (.fileResult true)) with
    done | ⟨same, kept⟩ | ⟨i, plain, from_, to, grown, size⟩
  · exact .inl done
  · rcases (advance_written h).2 last with loaded | done
    · exact .inr ⟨same.trans loaded, kept.trans chunks⟩
    · exact .inl (same.trans done)
  · rcases (advance_written h).2 last with loaded | done
    · rw [loaded] at from_; cases from_
    · rw [done] at from_; cases from_

/-- A failed file result while a chunk is being written ends the load. -/
theorem step_failed {s : Session} {kw keys j} (h : s.phase = .writing kw keys j) :
    stage (step s (.fileResult false)) = .done := by
  have at0 : stage (Adv s (.fileResult false)) = .done := by
    rw [advance_def, h]
    simp [rejectLoad_eqn, sendFrame_def, emit_def, stage, cls, Stage.of]
  rcases drain_chunks ((Adv s (.fileResult false)).pending.size / 8 + 1) (Adv s (.fileResult false)) with
    done | ⟨same, _⟩ | ⟨i, plain, from_, _⟩
  · exact done
  · exact same.trans at0
  · rw [at0] at from_; cases from_

end ProvableZdr.Gate.Proof.Files
