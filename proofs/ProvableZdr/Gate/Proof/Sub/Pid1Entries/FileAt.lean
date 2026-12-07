import ProvableZdr.Gate.Proof.Sub.Pid1Entries.MainStack
import ProvableZdr.Gate.Contracts.CallSetup.Arguments
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # The model file at the record point: statements

`WeightsFileAtRecord` (`Carrier.lean`) says that at the record point `0x400b5d`, in every WEIGHTS
phase `.weights kw keys j`, the model file is open for writing at offset `j * chunkSize 0`.

The record point is entered by the jump at `0x401146`, the end of the record scrub
`0x40108a .. 0x401146`, and by the fall-through from boot (`0x400b56`). The scrub is entered from
six arms: document (`0x400d93`), WEIGHTS (`0x400e2a`), ready (`0x400e6f`), reply (`0x400fa9`),
LOAD (`0x401000`) and FAIL (`0x401084`). A WEIGHTS phase at the record point comes from three of
them:

* LOAD: the creating open returned a descriptor, stored at `0x400ff3`; the phase is `.weights _ _ 0`;
* WEIGHTS: a chunk that is not the last was written and the index at `0x5510d8` incremented
  (`0x403216`);
* FAIL: a frame was refused in a WEIGHTS phase; the file and the index are those of the record
  point the read started from.

This file fixes the external premises, the fact the tails carry, and its two
readings at a state with a record (`RecordMemory`): by the gate's own bytes (`Kept`) and by the
monitor's phase (`Carried`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire Contracts.Reply

/-! ### Premises proved elsewhere -/

/-- The extra invariant at every reached state (`Invariant.extra`,
`Machine/Invariant.lean`). Used for the model inode at LOAD's creating open (`modelCursor`). -/
def ExtraHeld : Prop :=
  ∀ {h s w}, Invariant installed h s w → InvariantExtra h s

/-- Supplied by the read-section walk (`failArrival_of`). A selected PID-1
instruction of the read site that lands on the FAIL entry `0x40105c` does so after a record-point
visit, with the length of the refused frame in `r14`; `tag` is only a witness. -/
def FailArrival : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x40105c →
    s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2] →
    ∃ h0 s0 w0, ∃ (tag : UInt8) (body : ByteArray), Since h0 s0 w0 (h ++ [⟨s, .run i, u, es⟩]) u ∧
      lengthOk (monAt installed h0).session.phase tag body.size = true ∧
      u.regValue .r14 = BitVec.ofNat 64 body.size

/-- Supplied by the read-section walk (`failNoChild_of`). No child is
outstanding when the read site enters FAIL (the walk's `Trail.noChild`). -/
def FailNoChild : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x40105c →
    s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2] →
    outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none

/-- Supplied by the request arm. At the request arm's three failure exits into the
FAIL entry the gate's state byte is 3 (requests are served only in the ready state). -/
def RequestFailState : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    (s.RIP = 0x40100a ∨ s.RIP = 0x40102b ∨ s.RIP = 0x40105a) →
    Control.gateByte s 0x5510e0 = some 3

/-- Supplied by the send arms (document, ready, reply) and boot. At the three other jumps into the
record scrub and at boot's fall-through into the record point the gate's state byte is not 2:
it is 1 after the attestation document, 3 after the ready frame and after a reply, 0 at boot. -/
def SendArmsState : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    (s.RIP = 0x400d93 ∨ s.RIP = 0x400e6f ∨ s.RIP = 0x400fa9 ∨ s.RIP = 0x400b56) →
    Control.gateByte s 0x5510e0 ≠ some 2

/-! ### The carried fact -/

/-- The model file is ready at the offset of the chunk index stored at `0x5510d8`. -/
def FileAtIndex (s : KernelState) : Prop :=
  ∃ j, j < chunkCount ∧ bytesAt s 0x5510d8 (littleBytes 4 j) ∧
    Receive.ModelFileReady s (j * chunkSize 0)

/-- The carried fact by the gate's own bytes: in state 2 (WEIGHTS) the model file is ready at
the stored index. -/
def Kept (s : KernelState) : Prop :=
  Control.gateByte s 0x5510e0 = some 2 → FileAtIndex s

/-- The carried fact by the monitor: in a WEIGHTS phase the model file is ready at the phase's
index. `WeightsFileAtRecord` is `Carried` at every selected record point. -/
def Carried (h : List Edge) (s : KernelState) : Prop :=
  ∀ kw keys j, (monAt installed h).session.phase = .weights kw keys j →
    Receive.ModelFileReady s (j * chunkSize 0)

theorem littleBytes4_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (eq : littleBytes 4 a = littleBytes 4 b) : a = b := by
  rw [Receive.littleBytes4_eq, Receive.littleBytes4_eq] at eq
  have data := congrArg ByteArray.data eq
  simp only [Array.mk.injEq, List.cons.injEq, and_true] at data
  obtain ⟨b0, b1, b2, b3⟩ := data
  have n0 := congrArg UInt8.toNat b0
  have n1 := congrArg UInt8.toNat b1
  have n2 := congrArg UInt8.toNat b2
  have n3 := congrArg UInt8.toNat b3
  simp only [UInt8.toNat_ofNat'] at n0 n1 n2 n3
  omega

/-- With a record, the two readings agree: bytes to monitor. -/
theorem carried_of_kept {h : List Edge} {s : KernelState} {rx : Received} {ready : Bool}
    {next : Nat} (rec : RecordMemory s rx (monAt installed h).session.phase ready next)
    (kept : Kept s) : Carried h s := by
  intro kw keys j phase
  rw [phase] at rec
  simp only [RecordMemory] at rec
  obtain ⟨i, small, indexAt, file⟩ := kept (stateByte rec.1)
  have same : littleBytes 4 i = littleBytes 4 j :=
    bytesAt_unique (by rw [Receive.littleBytes4_size, Receive.littleBytes4_size]) indexAt
      rec.2.2.2.2.2.2.1
  have small' : j < chunkCount := rec.2.2.2.2.2.1
  have : i = j := littleBytes4_inj (by unfold chunkCount at small; omega)
    (by unfold chunkCount at small'; omega) same
  exact this ▸ file

/-- With a record, the two readings agree: monitor to bytes. -/
theorem kept_of_carried {h : List Edge} {s : KernelState} {rx : Received} {ready : Bool}
    {next : Nat} (rec : RecordMemory s rx (monAt installed h).session.phase ready next)
    (carried : Carried h s) : Kept s := by
  intro state
  obtain ⟨kw, keys, j, phase, _, _, small, indexAt⟩ := record_weights rec state
  exact ⟨j, small, indexAt, carried kw keys j phase⟩

/-- A state with no record of a WEIGHTS phase carries the fact vacuously. -/
theorem carried_of_state {h : List Edge} {s : KernelState} {rx : Received} {ready : Bool}
    {next : Nat} (rec : RecordMemory s rx (monAt installed h).session.phase ready next)
    (state : Control.gateByte s 0x5510e0 ≠ some 2) : Carried h s :=
  carried_of_kept rec fun two => (state two).elim

end ProvableZdr.Gate.Proof.Pid1Entries
