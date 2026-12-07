import ProvableZdr.Gate.Contracts.Attempt.Session
import ProvableZdr.Gate.Contracts.Reply.SessionDrain

/-! The parse stage of each session phase. Every phase that reads input
determines how far the statement's parsers (`nextFrame`, the WEIGHTS loop and
the request path) have advanced over the records it has dispatched. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def
  sealBeforeSleep_def noChild_def)

expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.rejectLoad as rejectLoad_eqn

/-- Phases grouped by parser progress. A frame in flight belongs to the phase it returns to. -/
inductive Cls where
  | attest
  | attested
  | load
  | creating (kw : ByteArray) (keys : Keys)
  | weights (kw : ByteArray) (keys : Keys) (j : Nat)
  | writing (kw : ByteArray) (keys : Keys) (j : Nat)
  | ready (keys : Keys) (i : Nat)
  | serving (keys : Keys) (i : Nat)
  | done

def cls : Phase → Cls
  | .attest => .attest
  | .drawing .. | .nsm .. => .attested
  | .load .. => .load
  | .creating kw keys => .creating kw keys
  | .weights kw keys j => .weights kw keys j
  | .writing kw keys j => .writing kw keys j
  | .ready keys i => .ready keys i
  | .starting keys i | .forking keys i .. | .waitingToKill keys i .. | .collecting keys i ..
  | .waitingToReply keys i .. => .serving keys i
  | .sending _ next => cls next
  | .truncating | .retryTruncate | .paused => .done

/-- The class transitions of one non-dispatch step. -/
inductive ClsStep : Cls → Cls → Prop where
  | same {c} : ClsStep c c
  | stop {c} : ClsStep c .done
  | toLoad : ClsStep .attested .load
  | toWeights {kw keys} : ClsStep (.creating kw keys) (.weights kw keys 0)
  | nextChunk {kw keys j} : j + 1 < chunkCount → ClsStep (.writing kw keys j) (.weights kw keys (j+1))
  | toReady {kw keys j} : ¬ j + 1 < chunkCount → ClsStep (.writing kw keys j) (.ready keys 0)
  | nextRequest {keys i} : ClsStep (.serving keys i) (.ready keys (i+1))

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

variable {s : Session} {input : Input}

open ProvableZdr.Gate.Contracts.Attempt (advance_start_some advance_start_none advance_prepare_some
  advance_prepare_none) in
macro "advStep " h:ident : tactic => `(tactic| (
  simp only [pause_def, emit_def, sendFrame_def, rejectLoad_eqn, sealBeforeSleep_def, noChild_def, cls, $h:ident]
  all_goals (repeat' split)
  all_goals (try (injections; subst_vars))
  all_goals (try simp only [cls, $h:ident])
  all_goals first
    | contradiction
    | exact ClsStep.same | exact ClsStep.stop | exact ClsStep.toLoad | exact ClsStep.toWeights
    | exact ClsStep.nextRequest | (apply ClsStep.nextChunk; assumption)
    | (apply ClsStep.toReady; assumption)))

theorem adv_attest (h : s.phase = .attest) : ClsStep .attest (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_drawing {ch n} (h : s.phase = .drawing ch n) : ClsStep .attested (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_nsm {sk} (h : s.phase = .nsm sk) : ClsStep .attested (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_load {sk} (h : s.phase = .load sk) : ClsStep .load (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_creating {kw keys} (h : s.phase = .creating kw keys) :
    ClsStep (.creating kw keys) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_weights {kw keys j} (h : s.phase = .weights kw keys j) :
    ClsStep (.weights kw keys j) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_writing {kw keys j} (h : s.phase = .writing kw keys j) :
    ClsStep (.writing kw keys j) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_ready {keys i} (h : s.phase = .ready keys i) :
    ClsStep (.ready keys i) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_starting {keys i} (h : s.phase = .starting keys i) :
    ClsStep (.serving keys i) (cls (Adv s input).phase) := by
  cases input
  case startTime t =>
    cases hd : requestDeadlines t s.lifetimeMs with
    | none => rw [ProvableZdr.Gate.Contracts.Attempt.advance_start_none h hd]; clear hd; advStep h
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [ProvableZdr.Gate.Contracts.Attempt.advance_start_some h hd]; clear hd; advStep h
  case prepareFailed t =>
    cases hd : requestDeadlines t s.lifetimeMs with
    | none => rw [ProvableZdr.Gate.Contracts.Attempt.advance_prepare_none h hd]; clear hd; advStep h
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [ProvableZdr.Gate.Contracts.Attempt.advance_prepare_some h hd]; clear hd; advStep h
  all_goals (rw [advance_def, h]; advStep h)

theorem adv_forking {keys i x y} (h : s.phase = .forking keys i x y) :
    ClsStep (.serving keys i) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_waitingToKill {keys i x y} (h : s.phase = .waitingToKill keys i x y) :
    ClsStep (.serving keys i) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_collecting {keys i y} (h : s.phase = .collecting keys i y) :
    ClsStep (.serving keys i) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_waitingToReply {keys i y f} (h : s.phase = .waitingToReply keys i y f) :
    ClsStep (.serving keys i) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_sending {f next} (h : s.phase = .sending f next) :
    ClsStep (cls next) (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_truncating (h : s.phase = .truncating) : ClsStep .done (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_retryTruncate (h : s.phase = .retryTruncate) : ClsStep .done (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

theorem adv_paused (h : s.phase = .paused) : ClsStep .done (cls (Adv s input).phase) := by
  rw [advance_def, h]; cases input <;> advStep h

/-- Every non-dispatch session step keeps the parser class or takes one of its listed steps. -/
theorem advance_cls (s : Session) (input : Input) : ClsStep (cls s.phase) (cls (Adv s input).phase) := by
  cases h : s.phase with
  | attest => exact adv_attest h
  | drawing => exact adv_drawing h
  | nsm => exact adv_nsm h
  | load => exact adv_load h
  | creating => exact adv_creating h
  | weights => exact adv_weights h
  | writing => exact adv_writing h
  | ready => exact adv_ready h
  | starting => exact adv_starting h
  | forking => exact adv_forking h
  | waitingToKill => exact adv_waitingToKill h
  | collecting => exact adv_collecting h
  | waitingToReply => exact adv_waitingToReply h
  | sending f next => exact adv_sending (f := f) (next := next) h
  | truncating => exact adv_truncating h
  | retryTruncate => exact adv_retryTruncate h
  | paused => exact adv_paused h

end ProvableZdr.Gate.Contracts.Reply
