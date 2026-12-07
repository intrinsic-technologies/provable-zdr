import ProvableZdr.Gate.Proof.Files.ModelMonitor
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor

/-! Copy of Files.WrittenChunks, with the monitor imports used by the chunk accounting.

Only the dispatch of a WEIGHTS record in a WEIGHTS phase adds a chunk to the
session's `writeModel` actions, and it adds the opened plaintext of that record.
Every other part of `Session.step` keeps the chunk list. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof.Written
open ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Reply
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def
  sealBeforeSleep_def noChild_def)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch

/-- The bytes of an appended array. -/
theorem toList_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  rw [packed_list, packed_list, packed_list, ByteArray.toList_data_append]

section Advance
variable {s : Session} {input : Input}

local macro "advKeeps " h:ident : tactic => `(tactic| (
  simp only [pause_def, emit_def, sendFrame_def, rejectLoad_eqn, sealBeforeSleep_def, noChild_def,
    $h:ident]
  all_goals (repeat' split)
  all_goals (try (injections; subst_vars))
  all_goals first
    | rfl
    | (simp [writtenChunks]; done)
    | (simp_all [writtenChunks]; done)))

private theorem adv_attest (h : s.phase = .attest) : writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_drawing {ch n} (h : s.phase = .drawing ch n) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_nsm {sk} (h : s.phase = .nsm sk) : writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_load {sk} (h : s.phase = .load sk) : writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_creating {kw keys} (h : s.phase = .creating kw keys) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_weights {kw keys j} (h : s.phase = .weights kw keys j) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_writing {kw keys j} (h : s.phase = .writing kw keys j) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_ready {keys i} (h : s.phase = .ready keys i) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_starting {keys i} (h : s.phase = .starting keys i) :
    writtenChunks (Adv s input) = writtenChunks s := by
  cases input
  case startTime t =>
    cases hd : requestDeadlines t s.lifetimeMs with
    | none => rw [ProvableZdr.Gate.Contracts.Attempt.advance_start_none h hd]; clear hd; advKeeps h
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [ProvableZdr.Gate.Contracts.Attempt.advance_start_some h hd]; clear hd; advKeeps h
  case prepareFailed t =>
    cases hd : requestDeadlines t s.lifetimeMs with
    | none => rw [ProvableZdr.Gate.Contracts.Attempt.advance_prepare_none h hd]; clear hd; advKeeps h
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [ProvableZdr.Gate.Contracts.Attempt.advance_prepare_some h hd]; clear hd; advKeeps h
  all_goals (rw [advance_def, h]; try advKeeps h)
private theorem adv_forking {keys i x y} (h : s.phase = .forking keys i x y) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_waitingToKill {keys i x y} (h : s.phase = .waitingToKill keys i x y) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_collecting {keys i y} (h : s.phase = .collecting keys i y) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_waitingToReply {keys i y f} (h : s.phase = .waitingToReply keys i y f) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_sending {f next} (h : s.phase = .sending f next) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_truncating (h : s.phase = .truncating) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_retryTruncate (h : s.phase = .retryTruncate) :
    writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]; cases input <;> advKeeps h
private theorem adv_paused (h : s.phase = .paused) : writtenChunks (Adv s input) = writtenChunks s := by
  rw [advance_def, h]

/-- The non-dispatch part of a session step adds no chunk. -/
theorem advance_chunks (s : Session) (input : Input) : writtenChunks (Adv s input) = writtenChunks s := by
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
  | sending => exact adv_sending h
  | truncating => exact adv_truncating h
  | retryTruncate => exact adv_retryTruncate h
  | paused => exact adv_paused h

theorem advance_bytes (s : Session) (input : Input) : modelBytes (Adv s input) = modelBytes s := by
  unfold modelBytes
  rw [advance_chunks]

end Advance

section Records

local macro "dispatchKeeps" : tactic => `(tactic| (
  rw [dispatch_eqn]
  split
  all_goals (try simp only [emit_def, sendFrame_def, rejectLoad_eqn, pause_def])
  all_goals (repeat' split)
  all_goals (simp_all [writtenChunks])))

/-- A record dispatched in the ATTEST phase adds no chunk. -/
theorem dispatch_chunks_attest {t : Session} (h : t.phase = .attest) (f : Frame) :
    writtenChunks (Dispatch t f) = writtenChunks t := by
  rcases t with ⟨life,phase,pending,actions⟩
  cases h
  rcases f with ⟨tag,body⟩
  dispatchKeeps

/-- A record dispatched in the LOAD phase adds no chunk. -/
theorem dispatch_chunks_load {t : Session} {sk} (h : t.phase = .load sk) (f : Frame) :
    writtenChunks (Dispatch t f) = writtenChunks t := by
  rcases t with ⟨life,phase,pending,actions⟩
  cases h
  rcases f with ⟨tag,body⟩
  dispatchKeeps

/-- A record dispatched in a READY phase adds no chunk. -/
theorem dispatch_chunks_ready {t : Session} {keys i} (h : t.phase = .ready keys i) (f : Frame) :
    writtenChunks (Dispatch t f) = writtenChunks t := by
  rcases t with ⟨life,phase,pending,actions⟩
  cases h
  rcases f with ⟨tag,body⟩
  dispatchKeeps

/-- A record dispatched in a WEIGHTS phase adds its opened plaintext, if it is a WEIGHTS
record that opens, and nothing otherwise. -/
theorem dispatch_chunks_weights {t : Session} {kw keys j} (h : t.phase = .weights kw keys j) (f : Frame) :
    writtenChunks (Dispatch t f) =
      writtenChunks t ++ (if f.kind = 3 then (openChunk kw j f.body).toList else []) := by
  rcases t with ⟨life,phase,pending,actions⟩
  cases h
  rcases f with ⟨tag,body⟩
  dispatchKeeps

theorem dispatch_bytes_attest {t : Session} (h : t.phase = .attest) (f : Frame) :
    modelBytes (Dispatch t f) = modelBytes t := by
  unfold modelBytes; rw [dispatch_chunks_attest h]

theorem dispatch_bytes_load {t : Session} {sk} (h : t.phase = .load sk) (f : Frame) :
    modelBytes (Dispatch t f) = modelBytes t := by
  unfold modelBytes; rw [dispatch_chunks_load h]

theorem dispatch_bytes_ready {t : Session} {keys i} (h : t.phase = .ready keys i) (f : Frame) :
    modelBytes (Dispatch t f) = modelBytes t := by
  unfold modelBytes; rw [dispatch_chunks_ready h]

/-- A WEIGHTS record that opens appends its plaintext to the accounted bytes. -/
theorem dispatch_bytes_chunk {t : Session} {kw keys j} (h : t.phase = .weights kw keys j) {f : Frame}
    (kind : f.kind = 3) {plain : ByteArray} (opened : openChunk kw j f.body = some plain) :
    modelBytes (Dispatch t f) = modelBytes t ++ plain.toList := by
  unfold modelBytes
  rw [dispatch_chunks_weights h]
  simp [kind, opened]

/-- A record of another kind adds no bytes in a WEIGHTS phase. -/
theorem dispatch_bytes_skip {t : Session} {kw keys j} (h : t.phase = .weights kw keys j) {f : Frame}
    (kind : f.kind ≠ 3) : modelBytes (Dispatch t f) = modelBytes t := by
  unfold modelBytes
  rw [dispatch_chunks_weights h]
  simp [kind]

end Records

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof.Written
