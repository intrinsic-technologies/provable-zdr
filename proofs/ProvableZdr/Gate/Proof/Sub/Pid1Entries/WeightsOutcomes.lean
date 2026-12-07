import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtReply
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.ReceiveWeightsAuthenticated

/-! # The monitor at the WEIGHTS marker and the final close

These facts retain the keys and the exact branch of the wire and file transitions. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries

open Spec Spec.Gate LinuxUser CallSetup Contracts.Wire Standards.NIST

/-- The WEIGHTS marker carries the same keys as the preceding record. The parser has
already authenticated the chunk and chosen the model write or the refusal. -/
theorem weightsMarkerData {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x400da8) :
    ∃ kw keys j chunk, kw.size = 16 ∧ keysAt s keys ∧ bytesAt s 0x4510a0 kw ∧ bytesAt s 0x4510c0 chunk ∧
      bytesAt s 0x5510d8 (littleBytes 4 j) ∧ j < chunkCount ∧ chunk.size = chunkSize j + 16 ∧
      (monAt installed h).session.phase =
        (match openChunk kw j chunk with
         | some _ => .writing kw keys j
         | none => .sending fail .paused) := by
  obtain ⟨h0, s0, w0, chunk, since, valid, session, chunkAt, _, state⟩ :=
    (walkGoal idleFrame readEdge_holds).2.1 inv sel pc
  have state0 := (since.static 0x5510e0 (.inr ⟨by decide, by decide⟩)).symm.trans state
  obtain ⟨kw, keys, j, phase, kwAt, kwSz, bound, jAt⟩ := record_weights since.record state0
  have layout := since.record
  rw [phase] at layout
  have key0 : keysAt s0 keys := layout.2.2.1
  obtain ⟨reqSz, repSz, reqAt, repAt⟩ := key0
  have key : keysAt s keys :=
    ⟨reqSz, repSz, since.bytes reqAt (by omega) (fun i hi => .inl ⟨by omega, by omega⟩),
     since.bytes repAt (by omega) (fun i hi => .inl ⟨by omega, by omega⟩)⟩
  rw [phase] at valid
  have size : chunk.size = chunkSize j + 16 := by simpa [lengthOk] using valid
  have jSz := Receive.littleBytes4_size j
  refine ⟨kw, keys, j, chunk, kwSz, key,
    since.bytes kwAt (by omega) (fun i hi => .inl ⟨by omega, by omega⟩), chunkAt,
    since.bytes jAt (by omega) (fun i hi => .inr ⟨by omega, by omega⟩), bound, size, ?_⟩
  rw [session]
  cases opened : openChunk kw j chunk with
  | some plain => exact (Receive.step_weights_frame _ kw keys j chunk plain phase size opened).1
  | none =>
    rcases FileAt.frame_phase _ phase size with writing | failPhase
    · have wire := Receive.weights_wire_authentication
        {(monAt installed h0).session with pending := .empty} (Frame.mk 3 chunk).encode
        kw keys j phase writing
      simp only [ByteArray.empty_append] at wire
      have small : chunk.size < 2^32 := by rw [size]; unfold chunkSize; split <;> decide
      have len := (encoded_fields (Frame.mk 3 chunk) small).2.2.1
      obtain ⟨plain, validOpen⟩ := wire.2.2
      rw [len] at validOpen
      have bodyEq := (encoded_fields (Frame.mk 3 chunk) small).2.2.2
      rw [bodyEq, opened] at validOpen
      contradiction
    · exact failPhase

theorem weightsMarkerOutcome {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x400da8) :
    ∃ kw keys j chunk, keysAt s keys ∧ bytesAt s 0x4510a0 kw ∧ bytesAt s 0x4510c0 chunk ∧
      bytesAt s 0x5510d8 (littleBytes 4 j) ∧ j < chunkCount ∧ chunk.size = chunkSize j + 16 ∧
      (monAt installed h).session.phase =
        (match openChunk kw j chunk with
         | some _ => .writing kw keys j
         | none => .sending fail .paused) := by
  obtain ⟨kw, keys, j, chunk, _, data⟩ := weightsMarkerData inv sel pc
  exact ⟨kw, keys, j, chunk, data⟩

set_option quotPrecheck false in
local macro "unfold_cipher" : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Hpke `ProvableZdr.Spec.Gate.Hpke.cipher)))

/-- READY encryption succeeds with the 16-byte reply key stored at the WEIGHTS record. -/
theorem sealReady_some {keys : Keys} (repSize : keys.rep.size = 16) :
    ∃ f, sealReady keys = some f := by
  have valid : (readyNonce.size == 12 &&
      GCM.SupportedLengths.maximum.A (8 * readyAAD.size) &&
      GCM.SupportedLengths.maximum.P (8 * "READY".toUTF8.size)) = true := by decide +kernel
  unfold sealReady Hpke.gcmSeal
  simp only [valid, guard, ↓reduceIte]
  unfold_cipher
  simp only [show keys.rep.data.size = 16 from repSize, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- A final model close with a recorded result chooses READY on zero and FAIL on error. -/
theorem weightsCloseOutcome {h : List Edge} {e : Edge} {c : Call} {n : Int} {kw keys j}
    {f : OpenFile} (phase : (monAt installed h).session.phase = .writing kw keys j)
    (short : (monAt installed h).session.pending.size < 8)
    (out : e.events.filterMap installed.vsock.output = [])
    (nsm : installed.nsm.observe e = ([], [])) (call : e.call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 3) (opened : e.callFile c = some f)
    (target : f.target = .file 7) (lastChunk : j + 1 = chunkCount)
    (full : (monAt installed h).fileBytes = chunkSize j) (result : c.result = some n) :
    (monAt installed (h ++ [e])).session.phase =
      if n == 0 then
        match sealReady keys with
        | some ready => .sending ready (.ready keys 0)
        | none => .sending fail .paused
      else .sending fail .paused := by
  have fold : monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
    simp only [monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have obs := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtReply
    ProvableZdr.Gate.Proof.Pid1Entries.FileAt.close_observe) phase (Receive.writing_idle phase) out nsm
    call pid nr opened target lastChunk full result
  rw [fold, obs, (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtReply
    ProvableZdr.Gate.Proof.Pid1Entries.FileAt.writing_feed)
      (a := {monAt installed h with fileBytes := 0}) phase short (n == 0),
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtReply
      ProvableZdr.Gate.Proof.Pid1Entries.FileAt.writing_step) phase short (n == 0)]
  cases (n == 0) <;> simp only [Bool.false_eq_true, ite_false, ite_true, show ¬ j+1 < chunkCount by omega]
  cases sealReady keys <;> rfl

end ProvableZdr.Gate.Proof.Pid1Entries
