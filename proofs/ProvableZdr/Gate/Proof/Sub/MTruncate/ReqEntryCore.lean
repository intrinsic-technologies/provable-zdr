import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkAll
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.Crypto.Word
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBody

/-! # K at one state, from the walk's clause (moved from `ReqEntryArrival.lean`)

`record_ready` and `reqEntryArrival_at` read only the walk's clause at the REQ/END entry
(`ReqAt`), so they sit here, below the history induction: `ReqEntryArrival.lean` imports
`Pid1Entries.LoadEntry`, whose closure reaches it. `Launch/StartSrc` uses them with the walk at a
state with source facts (`Pid1Entries.walk_src`). -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntry
open Spec Spec.Gate LinuxUser Pid1Entries

/-- State 3 at a record point: the phase is `.ready keys index`, with the keys and the counter
in BSS. -/
theorem record_ready {s : KernelState} {rx : Received} {p : Phase} {ready : Bool} {next : Nat}
    (rec : RecordMemory s rx p ready next) (state : Control.gateByte s 0x5510e0 = some 3) :
    ∃ keys index, p = .ready keys index ∧ keysAt s keys ∧
      bytesAt s 0x5510d0 (littleBytes 8 index) ∧ index < 2^64 := by
  cases p <;> simp only [RecordMemory] at rec
  case attest => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case load key => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case weights kw k j => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case ready k i => exact ⟨k, i, rfl, rec.2.2.1, rec.2.2.2.1, rec.2.2.2.2.1⟩

/-- K at one state, from the walk's clause at the REQ/END entry. -/
theorem reqEntryArrival_at {h : List Edge} {s : KernelState}
    (req : ReqAt h s (Machine.ThreadContext.capture s))
    (low : (s.regValue .r12).setWidth 32 = 2) :
    ∃ (h0 : List Edge) (s0 : KernelState) (w0 : Cursor) (keys : Keys) (index : Nat)
      (body : ByteArray),
      Pid1Entries.Since h0 s0 w0 h s ∧
      (monAt installed h0).session.phase = .ready keys index ∧ body.size = 1048 ∧
      (monAt installed h).session =
        Spec.Gate.step {(monAt installed h0).session with pending := .empty}
          (.wire (Frame.mk 2 body).encode) ∧
      bytesAt s 0x4510c0 body ∧ s.regValue .r14 = 1048 ∧
      keysAt s keys ∧ bytesAt s 0x5510d0 (littleBytes 8 index) ∧ index < 2^64 ∧
      (∀ i q, (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
        q.pipes = #[] ∧ q.inputClosed = false) := by
  obtain ⟨t, _, kind, h0, s0, w0, body, since, valid, session, bodyAt, r14, state⟩ := req
  have t2 : t = 2 := kind_of_low (v := 2) kind (low.trans rfl)
  subst t2
  have state0 : Control.gateByte s0 0x5510e0 = some 3 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  obtain ⟨keys, index, phase0, ⟨req16, rep16, reqAt0, repAt0⟩, counterAt0, small⟩ :=
    record_ready since.record state0
  have size : body.size = 1048 := by
    simpa [lengthOk] using valid
  have reqAt : bytesAt s 0x451060 keys.req :=
    since.bytes reqAt0 (by omega) fun i hi => .inl ⟨by omega, by omega⟩
  have repAt : bytesAt s 0x451070 keys.rep :=
    since.bytes repAt0 (by omega) fun i hi => .inl ⟨by omega, by omega⟩
  have counterSize := Crypto.littleBytes_size index
  have counterAt : bytesAt s 0x5510d0 (littleBytes 8 index) :=
    since.bytes counterAt0 (by omega) fun i hi => .inr ⟨by omega, by omega⟩
  refine ⟨h0, s0, w0, keys, index, body, since, phase0, size, session.1, bodyAt, ?_,
    ⟨req16, rep16, reqAt, repAt⟩, counterAt, small, since.fresh⟩
  change s.regValue .r14 = _ at r14
  rw [r14, size]
  try rfl

end ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntry
