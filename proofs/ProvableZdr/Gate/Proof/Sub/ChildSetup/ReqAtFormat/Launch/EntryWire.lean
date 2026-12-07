import ProvableZdr.Gate.Proof.Crypto.Word
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.EntryReads
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Idle

/-! # The wire link at the REQ/END entry

At the REQ/END entry `0x400e89` PID 1 has read one whole REQ or END record since the record point
`h0`. `reqEntryReads` (the read-section walk's clause at `0x400e89`, with the bytes read since
`h0`) gives the record's kind and length in `%r12` and `%r14`, its body in the receive buffer,
the gate's state byte, the session as the result of dispatching the record's frame from `h0`,
and the reads of the session socket since `h0` as the frame's encoding.

`reqEntryWire` adds what the launch header needs and the walk's clause does not state:

* the ready phase at `h0`, with its keys and counter in BSS: the record memory of the record
  point `h0` in state 3 (`record_ready`), kept by the read section (`Since.bytes`);
* no bytes pending at `h0`: the header preparation at the record point, which the source facts
  archive for every earlier state (`prep_origin`);
* no attempt active unless the session is starting one: `idle_of_record`.

The first two tie the buffer to `records (readsOf installed h)`, over which
`ChildFds.ForkRequest` is stated; the third names the attempt that is active at the launch
header. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser Contracts.Reply

/-- Copy of `Sub.MTruncate.ReqEntry.record_ready` (above the history induction through its
imports): the record memory in state 3 is the ready phase's. -/
theorem record_ready {s : KernelState} {rx : Received} {p : Phase} {ready : Bool} {next : Nat}
    (rec : RecordMemory s rx p ready next) (state : Control.gateByte s 0x5510e0 = some 3) :
    ∃ keys index, p = .ready keys index ∧ keysAt s keys ∧
      bytesAt s 0x5510d0 (littleBytes 8 index) ∧ index < 2^64 := by
  cases p <;> simp only [RecordMemory] at rec
  case attest => exact absurd ((Pid1Entries.stateByte rec.1).symm.trans state) (by decide)
  case load key => exact absurd ((Pid1Entries.stateByte rec.1).symm.trans state) (by decide)
  case weights kw k j =>
    exact absurd ((Pid1Entries.stateByte rec.1).symm.trans state) (by decide)
  case ready k i => exact ⟨k, i, rfl, rec.2.2.1, rec.2.2.2.1, rec.2.2.2.2.1⟩

/-- A nonempty history reaches one state: the target of its last edge. -/
theorem reached_unique {m : Model} {h : List Edge} {s t : KernelState} (nonempty : h ≠ [])
    (a : Reached m h s) (b : Reached m h t) : s = t := by
  rcases List.eq_nil_or_concat h with rfl | ⟨pre, e, rfl⟩
  · exact (nonempty rfl).elim
  · rw [List.concat_eq_append] at a b
    exact (Sub.SealSite.Plain.reached_last a).2.trans (Sub.SealSite.Plain.reached_last b).2.symm

/-- The header preparation at an earlier state of the history, from the source facts of the
later one. -/
theorem prep_origin {h0 rest : List Edge} {s0 s : KernelState} {w0 w : Cursor}
    (inv : Invariant installed (h0 ++ rest) s w) (src : SourceFacts (h0 ++ rest) s)
    (inv0 : Invariant installed h0 s0 w0) (nonempty : h0 ≠ []) : Extra.HeaderPrep h0 s0 := by
  cases rest with
  | nil =>
    rw [List.append_nil] at inv src
    obtain rfl : s = s0 := reached_unique nonempty inv.reached inv0.reached
    exact src.extra.session
  | cons x tail =>
    obtain ⟨v, prior⟩ := inv.prefix h0.length x (by simp)
    have at0 : Invariant installed h0 x.before v := by simpa only [List.take_left] using prior
    obtain rfl : x.before = s0 := reached_unique nonempty at0.reached inv0.reached
    exact (Sub.Kept.src_prefix src rfl).extra.session

/-- The wire link at the REQ/END entry. Since a record point `h0` in the ready phase, with no
bytes pending, PID 1 read exactly the encoding of the REQ or END frame whose body is in the
receive buffer; the session dispatched that frame; and no attempt is active unless the session
is starting one. -/
theorem reqEntryWire {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : Control.selected s) (pc : s.RIP = 0x400e89) :
    ∃ (h0 rest : List Edge) (keys : Keys) (index : Nat) (t : UInt8) (body : ByteArray),
      h = h0 ++ rest ∧
      (monAt installed h0).session.phase = .ready keys index ∧
      (monAt installed h0).session.pending = .empty ∧
      (t = 2 ∨ t = 6) ∧
      lengthOk (.ready keys index) t body.size = true ∧
      readsOf installed h = readsOf installed h0 ++ (Frame.mk t body).encode ∧
      (monAt installed h).session =
        Spec.Gate.step {(monAt installed h0).session with pending := .empty}
          (.wire (Frame.mk t body).encode) ∧
      ((monAt installed h).active = none ∨
        ∃ k i, (monAt installed h).session.phase = .starting k i) ∧
      s.regValue .r12 = BitVec.ofNat 64 t.toNat ∧
      s.regValue .r14 = BitVec.ofNat 64 body.size ∧
      bytesAt s 0x4510c0 body ∧ keysAt s keys ∧
      bytesAt s 0x5510d0 (littleBytes 8 index) ∧ index < 2^64 := by
  obtain ⟨t, h0, s0, w0, body, tags, kind, since, valid, fed, reads, bodyAt, len, state⟩ :=
    reqEntryReads inv src selected pc
  obtain ⟨rest, split, -⟩ := since.tail
  subst split
  -- the ready phase at the record point, with its keys and counter
  have state0 : Control.gateByte s0 0x5510e0 = some 3 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  obtain ⟨keys, index, phase0, ⟨req16, rep16, reqAt0, repAt0⟩, counterAt0, small⟩ :=
    record_ready since.record state0
  have reqAt : bytesAt s 0x451060 keys.req :=
    since.bytes reqAt0 (by omega) fun i hi => .inl ⟨by omega, by omega⟩
  have repAt : bytesAt s 0x451070 keys.rep :=
    since.bytes repAt0 (by omega) fun i hi => .inl ⟨by omega, by omega⟩
  have counterSize := Crypto.littleBytes_size index
  have counterAt : bytesAt s 0x5510d0 (littleBytes 8 index) :=
    since.bytes counterAt0 (by omega) fun i hi => .inr ⟨by omega, by omega⟩
  -- nothing is pending at the record point
  have nonempty : h0 ≠ [] := by
    rintro rfl
    exact nomatch (show Phase.attest = Phase.ready keys index from phase0)
  obtain ⟨_, _, cursor, _⟩ := prep_origin inv src since.inv0 nonempty
    (Machine.ThreadContext.capture s0) (Control.activeContext since.sel0.1 since.sel0.2)
    (by change s0.RIP.toNat ∈ Extra.headerPcs; rw [since.pc0]; decide)
  have pending0 : (monAt installed h0).session.pending = .empty := cursor.pending.trans (by rfl)
  -- the session after the record
  have session : (monAt installed (h0 ++ rest)).session =
      Spec.Gate.step {(monAt installed h0).session with pending := .empty}
        (.wire (Frame.mk t body).encode) := fed.1
  rw [phase0] at valid
  exact ⟨h0, rest, keys, index, t, body, rfl, phase0, pending0, tags, valid, reads, session,
    idle_of_record inv.endpoint.monitor phase0 tags valid session, kind, len, bodyAt,
    ⟨req16, rep16, reqAt, repAt⟩, counterAt, small⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
