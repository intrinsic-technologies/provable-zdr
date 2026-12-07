import ProvableZdr.Gate.Proof.Machine.EngineReadRequest
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.ReceiveReq
import ProvableZdr.Gate.Proof.ReceiveEnd
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor

/-! # The request of a REQ record read in the ready phase

Monitor-level facts for the launch header, with no machine state:

* a REQ record read whole in `.ready keys index`, with no bytes pending before it, that opens to
  `plain` certifies `plain` as the request of attempt `index` (`forkRequest_of_arrival`);
* the session after a REQ or END record does not move while PID 1 completes no call
  (`settled_stretch`), so a later `.starting` phase names the record's keys, counter and an
  accepted REQ (`arrival_started`, `end_not_started`). -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser Contracts.Reply
open ProvableZdr.Gate.Contracts.Attempt (advance_def drain_def reading_def)

/-! ### The session after the record -/

/-- The phases a dispatched REQ or END record leaves the session in. -/
def Settled : Phase → Prop
  | .starting .. | .sending .. | .truncating => True
  | _ => False

/-- An NSM reply does not move a settled session. -/
theorem settled_nsm {S : Session} (settled : Settled S.phase) (raw : ByteArray) :
    step S (.nsm raw) = S := by
  obtain ⟨life, p, bytes, acts⟩ := S
  cases p <;> first | exact settled.elim | skip
  all_goals
    unfold step
    rw [advance_def]
    simp only []
    rw [drain_def]
    simp only [reading_def, Bool.not_false, Bool.true_or, ↓reduceIte, pure, Id.run]

/-- The session after a REQ record is settled. -/
theorem req_settled {S0 : Session} {keys index} {body : ByteArray}
    (phase : S0.phase = .ready keys index) (size : body.size = 1048) :
    Settled (step {S0 with pending := .empty} (.wire (Frame.mk 2 body).encode)).phase := by
  rw [Receive.request_wire_result (s := {S0 with pending := .empty}) phase (by simp) size]
  split <;> trivial

/-- The session after an END record is settled. -/
theorem end_settled {S0 : Session} {keys index} {body : ByteArray}
    (phase : S0.phase = .ready keys index) (size : body.size = 27) :
    Settled (step {S0 with pending := .empty} (.wire (Frame.mk 6 body).encode)).phase := by
  rw [Receive.end_wire_result (s := {S0 with pending := .empty}) phase (by simp) size]
  split <;> trivial

/-- An END record does not start an attempt. -/
theorem end_not_started {S0 : Session} {keys index} {body : ByteArray} {keys' i'}
    (phase : S0.phase = .ready keys index) (size : body.size = 27)
    (started : (step {S0 with pending := .empty} (.wire (Frame.mk 6 body).encode)).phase =
      .starting keys' i') : False := by
  rw [Receive.end_wire_result (s := {S0 with pending := .empty}) phase (by simp) size] at started
  split at started <;> cases started

/-- A REQ record that leaves the session starting was opened with the ready phase's keys and
counter, and the attempt started is that counter's. -/
theorem arrival_started {S0 : Session} {keys index} {body : ByteArray} {keys' i'}
    (phase : S0.phase = .ready keys index) (size : body.size = 1048)
    (started : (step {S0 with pending := .empty} (.wire (Frame.mk 2 body).encode)).phase =
      .starting keys' i') :
    ∃ plain, openReq keys index ⟨2, body⟩ = some plain ∧ keys' = keys ∧ i' = index := by
  rw [Receive.request_wire_result (s := {S0 with pending := .empty}) phase (by simp) size]
    at started
  cases opened : openReq keys index ⟨2, body⟩ with
  | none => rw [opened] at started; cases started
  | some plain =>
    rw [opened] at started
    injection started with k i
    exact ⟨plain, rfl, k.symm, i.symm⟩

/-! ### The record certifies the request -/

/-- A REQ record is the first record of its encoding followed by anything. -/
theorem records_request (body tail : ByteArray) (size : body.size = 1048) :
    records ((Frame.mk 2 body).encode ++ tail) = ⟨2, body⟩ :: records tail := by
  obtain ⟨magic, tag, len, payload⟩ := encoded_fields ⟨2, body⟩ (by change body.size < 2^32; omega)
  have total := encoded_size ⟨2, body⟩
  rw [Receive.records_frame _ tail body.size total magic len, tag]
  exact congrArg (· :: records tail) (congrArg (Frame.mk 2) payload)

/-- A REQ record read whole in `.ready keys index`, with nothing pending before it, that opens to
`plain` certifies `plain` as the request of attempt `index` at every later cut. -/
theorem forkRequest_of_arrival {h0 rest : List Edge} {keys index} {body plain : ByteArray}
    (phase : (monAt installed h0).session.phase = .ready keys index)
    (pending : (monAt installed h0).session.pending = .empty)
    (size : body.size = 1048)
    (reads : readsOf installed (h0 ++ rest) = readsOf installed h0 ++ (Frame.mk 2 body).encode)
    (opened : openReq keys index ⟨2, body⟩ = some plain) :
    ∃ weights, ChildFds.ForkRequest (h0 ++ rest) index plain weights := by
  obtain ⟨⟨g, parse, wit⟩, -⟩ := monInv_all h0
  change ParseInv _ g (monAt installed h0).session at parse
  rcases parse with done | ⟨cs, recs, stage⟩
  · rw [phase] at done; cases done
  rw [phase] at stage
  obtain ⟨kw, cs2, cs4, weights, loaded, loop, path⟩ := stage
  obtain ⟨a, cs1, ld, sk, ghost, attest, loadAt, key⟩ := loaded
  let f : Frame := ⟨2, body⟩
  refine ⟨weights, g, keys, cs ++ [f], kw, cs2 ++ [f], cs4 ++ [f], fun X => ⟨records X, ?_⟩,
    fun sk' atKey => ?_, ⟨a, cs1 ++ [f], ld, sk, ghost, fun R => ?_, fun k R => ?_, key⟩,
    fun R => ?_, fun R => ?_⟩
  · rw [reads, ByteArray.append_assoc, recs, pending, ByteArray.empty_append,
      records_request body X size, List.append_assoc]
    rfl
  · obtain ⟨pre, tail, split, atCut⟩ := wit sk' atKey
    exact ⟨pre, tail ++ rest, by simp [split], atCut⟩
  · simpa only [List.append_assoc] using attest ([f] ++ R)
  · simpa only [List.append_assoc] using loadAt k ([f] ++ R)
  · simpa only [List.append_assoc] using loop ([f] ++ R)
  · have accepted : RequestPath keys index index (f :: R) plain :=
      .accept (by change lengthOk _ 2 body.size = true; rw [size]; rfl)
        (by simp [validEnd, f]) opened
    simpa only [List.append_assoc, List.singleton_append] using
      path index (f :: R) plain (Nat.le_refl _) accepted

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
