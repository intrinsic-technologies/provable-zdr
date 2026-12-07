import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadReturn
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtRecordSrc
import ProvableZdr.Gate.Contracts.Receive.WeightsControl
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRows

/-! # The WEIGHTS entry at a marker, tied to its record point

At a WEIGHTS marker (`0x400da8`) with source facts, the read section's walk (`read_trace`) gives
the arrival of a WEIGHTS frame since a record-point visit. `entry_at_marker` returns that record
point together with the carrier's entry facts (`Receive.WeightsEntryWith`) for the chunk
parameters `kw keys j` of the record's phase, so that the facts the carrier proves later can be
tied back to the record. The model file at the record point is `WeightsFileAtRecordSrc`, asked at
that one earlier state. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.Kept

/-- `WeightsMainStack` at a state with source facts (`Pid1Entries.main_rsp_src` on the network
track). -/
def MainStackSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400da8 → s.regValue .rsp = 0x44bfa0

/-- A nonempty history reaches one state. -/
theorem reached_unique {h : List Edge} {s t : KernelState} (nonempty : h ≠ [])
    (a : Reached installed h s) (b : Reached installed h t) : s = t := by
  rcases List.eq_nil_or_concat h with rfl | ⟨pre, e, rfl⟩
  · exact (nonempty rfl).elim
  · rw [List.concat_eq_append] at a b
    exact (Sub.SealSite.Plain.reached_last a).2.trans (Sub.SealSite.Plain.reached_last b).2.symm

/-- The source facts at a state reached by a prefix of the history. -/
theorem src_at_prefix {h0 rest : List Edge} {s0 s : KernelState} {w0 w : Cursor}
    (inv : Invariant installed (h0 ++ rest) s w) (src : SourceFacts (h0 ++ rest) s)
    (inv0 : Invariant installed h0 s0 w0) (nonempty : h0 ≠ []) : SourceFacts h0 s0 := by
  cases rest with
  | nil =>
    rw [List.append_nil] at inv src
    obtain rfl := reached_unique nonempty inv.reached inv0.reached
    exact src
  | cons x tail =>
    obtain ⟨v, snap⟩ := inv.prefix h0.length x (by simp)
    have invX : Invariant installed h0 x.before v := by simpa using snap
    obtain rfl := reached_unique nonempty inv0.reached invX.reached
    exact src_prefix src rfl

/-- The record point of a WEIGHTS arrival: its phase, and the carrier's entry facts for that
phase's chunk parameters. -/
structure MarkerEntry (h : List Edge) (s : KernelState) (kw : ByteArray) (keys : Keys) (j : Nat)
    : Prop where
  record : ∃ h0 s0 w0, Since h0 s0 w0 h s ∧ (monAt installed h0).session.phase = .weights kw keys j
  entry : Receive.WeightsEntryWith h s kw keys j

/-- At a selected WEIGHTS marker with source facts, the arrival's record point and the entry
facts for its chunk. -/
theorem entry_at_marker (file : WeightsFileAtRecordSrc) (stack : MainStackSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x400da8) : ∃ kw keys j, MarkerEntry h s kw keys j := by
  have vis := (QuietRest.ParentWire.read_trace inv src).2.1.visible _ (Control.activeContext sel.1 sel.2)
  change Vis (Machine.ThreadContext.capture s).RIP.toNat h s _ at vis
  have ip : (Machine.ThreadContext.capture s).RIP.toNat = 0x400da8 := by
    change s.RIP.toNat = 0x400da8; rw [pc]; rfl
  rw [ip] at vis
  change ArrivalAt 3 2 _ _ _ ∧ _ at vis
  obtain ⟨arr, child⟩ := vis
  obtain ⟨h0, s0, w0, chunk, arr⟩ := arr
  obtain ⟨since, arr⟩ := arr
  obtain ⟨valid, arr⟩ := arr
  obtain ⟨fed, arr⟩ := arr
  obtain ⟨chunkAt, r14, state⟩ := arr
  have sess : (monAt installed h).session = Spec.Gate.step
      {(monAt installed h0).session with pending := .empty} (.wire (Frame.mk 3 chunk).encode) := by
    unfold Fed at fed; first | exact fed.1 | exact fed
  have state0 : Control.gateByte s0 0x5510e0 = some 2 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  obtain ⟨kw, keys, j, phase0, kwAt0, kwSize, small, indexAt0⟩ := record_weights since.record state0
  have size : chunk.size = chunkSize j + 16 := by
    rw [phase0] at valid
    simpa [lengthOk] using valid
  obtain ⟨rest, split, _⟩ := since.tail
  have nonempty : h0 ≠ [] := by
    rintro rfl
    exact nomatch (show Phase.attest = Phase.weights kw keys j from phase0)
  have src0 : SourceFacts h0 s0 := src_at_prefix (split ▸ inv) (split ▸ src) since.inv0 nonempty
  obtain ⟨fileNow⟩ := since.files _ (file since.inv0 src0 since.sel0 since.pc0 phase0)
  have kwAt : bytesAt s 0x4510a0 kw :=
    since.bytes kwAt0 (by omega) fun i hi => .inl ⟨by omega, by omega⟩
  have indexSize := Receive.littleBytes4_size j
  have indexAt : bytesAt s 0x5510d8 (littleBytes 4 j) :=
    since.bytes indexAt0 (by omega) fun i hi => .inr ⟨by omega, by omega⟩
  refine ⟨kw, keys, j, ⟨⟨h0, s0, w0, since, phase0⟩, child, chunk, fileNow.fd, fileNow.opened,
    fileNow.md, fileNow.sz, fileNow.ps, kwSize, small, size, r14, stack inv src sel pc, kwAt, chunkAt,
    indexAt, fileNow.fdSmall, fileNow.fdMem inv.endpoint.refined.machine sel, fileNow.lookup,
    fileNow.target, fileNow.writable, fileNow.offset, fileNow.meta7, fileNow.vm, fileNow.storage,
    ?_⟩⟩
  intro plain opened
  have recv0 : Contracts.Wire.Receiving (monAt installed h0).session.phase := by
    rw [phase0]; exact .weights kw keys j
  obtain ⟨phase, action⟩ :=
    Receive.step_weights_frame (monAt installed h0).session kw keys j chunk plain phase0 size opened
  rw [sess]
  exact ⟨phase, action, since.fileBytes.trans (Receive.fileBytes_zero_when_receiving recv0)⟩

end ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
