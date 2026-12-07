import ProvableZdr.Gate.Contracts.Receive.ReadFrameSyscall

/-! # LOAD and WEIGHTS entry facts from the read section

The gate reads one frame between the record point `0x400b5d` and the phase dispatch at
`0x400d21`, then enters LOAD at `0x400fb8` or WEIGHTS at `0x400da8`.

This file fixes the statements the read-section walk has to deliver and derives the two entry
leaves from them:

* `Since h0 s0 w0 h s`: `(h, s)` lies after a selected visit `(h0, s0)` of the record point, with
  no vsock output since, the session scalars and key block unchanged, the model file kept, and
  the monitor's active attempt, if any, fresh.
* `Arrival tag state h s`: the monitor has just dispatched one complete frame of kind `tag` whose
  body is in the receive buffer, and the gate's state byte is `state`.
* `LoadArrival`, `WeightsArrival`: `Arrival` at the two entry points (output of the walk).
* `WeightsFileAtRecord`: the model file is ready at the record point in every WEIGHTS phase.
* `WeightsMainStack`: the main frame's stack pointer at `0x400da8`.
* `loadEntryKey_of_arrival`, `loadEntry_of_arrival`, `weightsEntry_of_arrival`: the leaves. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Wire Contracts.Reply

/-! ### Statements -/

/-- BSS addresses the read section never writes: the key block `0x451040 .. 0x4510bf`
(secret scalar, request/reply keys, weights key) and the session scalars `0x5510d0 .. 0x5510e0`
(counter, chunk index, model descriptor, state byte). The receive buffer lies between them. -/
def Static (a : Nat) : Prop :=
  (0x451040 ≤ a ∧ a < 0x4510c0) ∨ (0x5510d0 ≤ a ∧ a < 0x5510e1)

/-- The monitor's active attempt, if any, is fresh: it has no pipe yet and its input is open.
`feed` only ever makes a new `{beginAt := pos}` active, so this holds from a receiving phase
(where no attempt is active) through the frame that starts a request. -/
def FreshActive (a : Monitor) : Prop :=
  ∀ i q, a.active = some i → a.attempts[i]? = some q → q.pipes = #[] ∧ q.inputClosed = false

/-- `(h, s)` lies after the selected record-point state `(h0, s0)`. -/
structure Since (h0 : List Edge) (s0 : KernelState) (w0 : Cursor) (h : List Edge)
    (s : KernelState) : Prop where
  inv0 : Invariant installed h0 s0 w0
  sel0 : Control.selected s0
  pc0 : s0.RIP = 0x400b5d
  tail : ∃ rest, h = h0 ++ rest ∧ ∀ e ∈ rest, e.events.filterMap installed.vsock.output = []
  static : ∀ a, Static a → Control.gateByte s a = Control.gateByte s0 a
  files : ∀ off, Receive.ModelFileReady s0 off → Receive.ModelFileReady s off
  fileBytes : (monAt installed h).fileBytes = (monAt installed h0).fileBytes
  fresh : FreshActive (monAt installed h)

/-- One complete frame of kind `tag` has been read since a record-point visit: its length is the
one the monitor accepts in the phase of that visit, the monitor's session is the result of
dispatching exactly that frame, its body is in the receive buffer with its length in `r14`, and
the gate's state byte is `state`. -/
def Arrival (tag state : UInt8) (h : List Edge) (s : KernelState) : Prop :=
  ∃ h0 s0 w0 body, Since h0 s0 w0 h s ∧
    lengthOk (monAt installed h0).session.phase tag body.size = true ∧
    (monAt installed h).session =
      Spec.Gate.step {(monAt installed h0).session with pending := .empty}
        (.wire (Frame.mk tag body).encode) ∧
    bytesAt s 0x4510c0 body ∧
    s.regValue .r14 = BitVec.ofNat 64 body.size ∧
    Control.gateByte s 0x5510e0 = some state

/-- Read-section walk, LOAD arm: a LOAD frame (kind 4) arrives at `0x400fb8` in state 1. -/
def LoadArrival : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fb8 → Arrival 4 1 h s

/-- Read-section walk, WEIGHTS arm: a WEIGHTS frame (kind 3) arrives at `0x400da8` in state 2. -/
def WeightsArrival : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400da8 → Arrival 3 2 h s

/-- At the record point in a WEIGHTS phase the model file is open for writing at the offset of
the next chunk. -/
def WeightsFileAtRecord : Prop :=
  ∀ {h s w kw keys j}, Invariant installed h s w → Control.selected s → s.RIP = 0x400b5d →
    (monAt installed h).session.phase = .weights kw keys j →
    Receive.ModelFileReady s (j * chunkSize 0)

/-- The main frame's stack pointer at WEIGHTS' entry. -/
def WeightsMainStack : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400da8 →
    s.regValue .rsp = 0x44bfa0

/-- The statement of `Receive.LoadEntry` (which names the session secret since its last
conjunct was added): the key at `0x451040` is `sk`. -/
def LoadEntryKey : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fb8 →
    ∃ key body, key.size = 32 ∧ body.size = 97 ∧ bytesAt s 0x451040 key ∧ bytesAt s 0x4510c0 body ∧
      (monAt installed h).session.phase =
        (match openLoad key body with
         | some (kw, keys) => .creating kw keys
         | none => .sending fail .paused) ∧
      (∀ k, Receive.HistKey installed h k → sk (rxAt installed h) = some k) ∧
      (∃ raw d, (rxAt installed h).nsm.head? = some raw ∧ document raw = some d) ∧
      w.ready = false ∧ w.next = 0 ∧ sk (rxAt installed h) = some key

/-! ### The record at the walk's origin -/

theorem stateByte {s : KernelState} {v : UInt8} (stored : bytesAt s 0x5510e0 (octets [v])) :
    Control.gateByte s 0x5510e0 = some v :=
  gateByte_of_bytesAt stored ⟨0, Nat.one_pos⟩

theorem record_load {s : KernelState} {rx : Received} {p : Phase} {ready : Bool} {next : Nat}
    (rec : RecordMemory s rx p ready next) (state : Control.gateByte s 0x5510e0 = some 1) :
    ∃ key, p = .load key ∧ sk rx = some key ∧ key.size = 32 ∧ bytesAt s 0x451040 key ∧
      ready = false ∧ next = 0 := by
  cases p <;> simp only [RecordMemory] at rec
  case attest => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case load key => exact ⟨key, rfl, rec.2⟩
  case weights kw k j => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case ready k i => exact absurd ((stateByte rec.1).symm.trans state) (by decide)

theorem record_weights {s : KernelState} {rx : Received} {p : Phase} {ready : Bool} {next : Nat}
    (rec : RecordMemory s rx p ready next) (state : Control.gateByte s 0x5510e0 = some 2) :
    ∃ kw keys j, p = .weights kw keys j ∧ bytesAt s 0x4510a0 kw ∧ kw.size = 16 ∧ j < chunkCount ∧
      bytesAt s 0x5510d8 (littleBytes 4 j) := by
  cases p <;> simp only [RecordMemory] at rec
  case attest => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case load key => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case weights kw k j =>
    exact ⟨kw, k, j, rfl, rec.2.2.2.1, rec.2.2.2.2.1, rec.2.2.2.2.2.1, rec.2.2.2.2.2.2.1⟩
  case ready k i => exact absurd ((stateByte rec.1).symm.trans state) (by decide)

theorem Since.record {h0 s0 w0 h s} (since : Since h0 s0 w0 h s) :
    RecordMemory s0 (rxAt installed h0) (monAt installed h0).session.phase w0.ready w0.next :=
  since.inv0.endpoint.memory.record ⟨since.sel0.1, since.sel0.2, since.pc0⟩

/-- A byte string inside the static block is the same at `s` as at the walk's origin. -/
theorem Since.bytes {h0 s0 w0 h s} (since : Since h0 s0 w0 h s) {addr : Nat} {bs : ByteArray}
    (old : bytesAt s0 addr bs) (nonempty : 0 < bs.size)
    (inside : ∀ i < bs.size, Static (addr + i)) : bytesAt s addr bs :=
  Receive.bytesAt_of_gateByte_eq old nonempty fun i hi => since.static _ (inside i hi)

/-! ### The entry leaves -/

theorem loadEntryKey_of_arrival (arrival : LoadArrival) : LoadEntryKey := by
  intro h s w inv sel pc
  obtain ⟨h0, s0, w0, body, since, valid, session, bodyAt, _, state⟩ := arrival inv sel pc
  have state0 : Control.gateByte s0 0x5510e0 = some 1 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  obtain ⟨key, phase0, derived, keySize, keyAt0, ready0, _⟩ := record_load since.record state0
  obtain ⟨rest, split, quiet⟩ := since.tail
  subst split
  have size : body.size = 97 := by
    rw [phase0] at valid
    simpa [lengthOk] using valid
  have keyAt : bytesAt s 0x451040 key :=
    since.bytes keyAt0 (by omega) fun i hi => .inl ⟨by omega, by omega⟩
  obtain ⟨hist, doc⟩ := Receive.loadKey_of_record inv phase0 derived
  obtain ⟨ready, next⟩ := Receive.cursor_zero_of_quiet_suffix since.inv0 inv ready0 quiet
  refine ⟨key, body, keySize, size, keyAt, bodyAt, ?_, hist, doc, ready, next,
    sk_extends (received_prefix installed h0 rest).2.1 derived⟩
  rw [session]
  exact Receive.step_load_frame _ key body phase0 size

theorem loadEntry_of_arrival (arrival : LoadArrival) : Receive.LoadEntry :=
  fun inv sel pc => loadEntryKey_of_arrival arrival inv sel pc

/-- The conclusion of `Receive.WeightsEntry` at one state. -/
def WeightsEntryAt (h : List Edge) (s : KernelState) : Prop :=
  ∃ kw keys j chunk fd opened md sz ps,
    kw.size = 16 ∧ j < chunkCount ∧ chunk.size = chunkSize j + 16 ∧
    s.regValue .r14 = BitVec.ofNat 64 chunk.size ∧
    s.regValue .rsp = 0x44bfa0 ∧
    bytesAt s 0x4510a0 kw ∧
    bytesAt s 0x4510c0 chunk ∧
    bytesAt s 0x5510d8 (littleBytes 4 j) ∧
    fd ≤ 0x7fffffff ∧ X86Proofs.memLoad s.external 0x5510dc 32 = BitVec.ofNat 32 fd ∧
    descriptorFile? s pid1 fd = some opened ∧
    opened.target = .file 7 ∧ opened.Writable ∧
    opened.offset = j * chunkSize 0 ∧
    s.external.fileSystem.metadata.get? 7 = some md ∧
    LinuxUserProofs.VM.FileWriteInvariant s.external 7 sz ps ∧
    Files.WeightsStorage 222 s.external ∧
    (∀ plain : ByteArray, openChunk kw j chunk = some plain →
      (monAt installed h).session.phase = .writing kw keys j ∧
      (monAt installed h).session.actions.back? =
        some (.writeModel j plain (j + 1 == chunkCount)) ∧
      (monAt installed h).fileBytes = 0)

/-- The weights entry at one state `0x400da8`: from the arrival there, the model file at the
record point the arrival started from, and the main-stack pointer. The file premise is asked only
at that one earlier record point, so an induction along the history can supply it. -/
theorem weightsEntryAt {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (arrival : Arrival 3 2 h s)
    (files : ∀ {h0 s0 w0 kw keys j}, Since h0 s0 w0 h s →
      (monAt installed h0).session.phase = .weights kw keys j →
      Receive.ModelFileReady s0 (j * chunkSize 0))
    (stack : s.regValue .rsp = 0x44bfa0) : WeightsEntryAt h s := by
  obtain ⟨h0, s0, w0, chunk, since, valid, session, chunkAt, r14, state⟩ := arrival
  have state0 : Control.gateByte s0 0x5510e0 = some 2 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  obtain ⟨kw, keys, j, phase0, kwAt0, kwSize, small, indexAt0⟩ := record_weights since.record state0
  have size : chunk.size = chunkSize j + 16 := by
    rw [phase0] at valid
    simpa [lengthOk] using valid
  obtain ⟨file⟩ := since.files _ (files since phase0)
  have kwAt : bytesAt s 0x4510a0 kw :=
    since.bytes kwAt0 (by omega) fun i hi => .inl ⟨by omega, by omega⟩
  have indexSize := Receive.littleBytes4_size j
  have indexAt : bytesAt s 0x5510d8 (littleBytes 4 j) :=
    since.bytes indexAt0 (by omega) fun i hi => .inr ⟨by omega, by omega⟩
  refine ⟨kw, keys, j, chunk, file.fd, file.opened, file.md, file.sz, file.ps, kwSize, small, size,
    r14, stack, kwAt, chunkAt, indexAt, file.fdSmall,
    file.fdMem inv.endpoint.refined.machine sel, file.lookup, file.target, file.writable,
    file.offset, file.meta7, file.vm, file.storage, ?_⟩
  intro plain opened
  have recv0 : Receiving (monAt installed h0).session.phase := by
    rw [phase0]; exact .weights kw keys j
  obtain ⟨phase, action⟩ :=
    Receive.step_weights_frame (monAt installed h0).session kw keys j chunk plain phase0 size opened
  rw [session]
  exact ⟨phase, action, since.fileBytes.trans (Receive.fileBytes_zero_when_receiving recv0)⟩

theorem weightsEntry_of_arrival (arrival : WeightsArrival) (files : WeightsFileAtRecord)
    (stack : WeightsMainStack) : Receive.WeightsEntry :=
  fun inv sel pc => weightsEntryAt inv sel (arrival inv sel pc)
    (fun since phase => files since.inv0 since.sel0 since.pc0 phase) (stack inv sel pc)

end ProvableZdr.Gate.Proof.Pid1Entries
