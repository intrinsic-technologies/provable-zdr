import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameTrace
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkArrive
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Reply.SessionStage

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude X86Proofs Contracts.Wire Pid1Entries

set_option quotPrecheck false
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch

/-- A complete frame of the accepted size is dispatched in one monitor step. -/
private theorem dispatch_frame {sess : Session} {kind : UInt8} {chunk : ByteArray}
    (reads : Receiving sess.phase) (valid : lengthOk sess.phase kind chunk.size = true)
    (fits : chunk.size < 2^32) :
    Spec.Gate.step {sess with pending := .empty} (.wire (Frame.mk kind chunk).encode) =
      Dispatch {sess with pending := .empty} ⟨kind,chunk⟩ := by
  let before := {sess with pending := ByteArray.empty}
  obtain ⟨magic,tag,len,payload⟩ := encoded_fields (Frame.mk kind chunk) fits
  have parse := read_parse (s := before) reads (Frame.mk kind chunk).encode (by
    simp only [before,ByteArray.empty_append,wire_size,len]; exact Nat.le_refl _)
  cases parse with
  | buffer short _ =>
    simp only [before,ByteArray.empty_append,wire_size,len] at short
    omega
  | reject _ wrong _ _ =>
    simp [before,magic,tag,len,header_length,valid] at wrong
  | dispatch _ _ _ _ run =>
    simpa only [before,ByteArray.empty_append,tag,wire_size,payload] using run

private theorem nonweights_dispatch {sess : Session} {kind : UInt8} {body : ByteArray}
    (reads : Receiving sess.phase) (other : kind = 1 ∨ kind = 2 ∨ kind = 4 ∨ kind = 6)
    (kw : ByteArray) (keys : Keys) (j : Nat) :
    Contracts.Reply.cls (Dispatch {sess with pending := .empty} ⟨kind,body⟩).phase ≠ .writing kw keys j := by
  obtain ⟨life,phase,pending,actions⟩ := sess
  cases reads <;> rcases other with rfl | rfl | rfl | rfl <;> rw [read_dispatch_eq]
  all_goals repeat' split
  all_goals intro eq; cases eq <;> simp_all

private theorem nonweights_arrival {h s kind state} (arrived : Arrival kind state h s)
    (other : kind = 1 ∨ kind = 2 ∨ kind = 4 ∨ kind = 6) :
    (monAt installed h).session.pending.size < 8 ∧
      ∀ kw keys j, Contracts.Reply.cls (monAt installed h).session.phase ≠ .writing kw keys j := by
  obtain ⟨h0,s0,w0,body,since,valid,session,_⟩ := arrived
  have fits : body.size < 2^32 := by
    rcases other with rfl | rfl | rfl | rfl <;> simp [lengthOk] at valid <;> omega
  rw [session,dispatch_frame since.receiving valid fits]
  refine ⟨?_,nonweights_dispatch since.receiving other⟩
  rw [(privconst% ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol ProvableZdr.Gate.Contracts.Wire.dispatch_empty) since.receiving]
  decide

/-- ATTEST, REQ/END and LOAD dispatch a complete input frame. None can start a model write. -/
theorem nonweights_read_marker {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat ∈ [0x400d32,0x400e89,0x400fb8]) :
    (monAt installed h).session.pending.size < 8 ∧
      ∀ kw keys j, Contracts.Reply.cls (monAt installed h).session.phase ≠ .writing kw keys j := by
  have vis := (FrameBoundary.trace inv (fun cut =>
    ⟨Kept.parts_of_src (Kept.src_prefix src cut),(Kept.src_prefix src cut).extra.session⟩)).live sel
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
  unfold Vis at vis
  rcases pc with pc | pc | pc
  · rw [pc,show locTable.lookup 0x400d32 = some .attest from by decide] at vis
    exact nonweights_arrival vis.1.live (.inl rfl)
  · rw [pc,show locTable.lookup 0x400e89 = some .request from by decide] at vis
    obtain ⟨kind,tags,_,arrived⟩ := vis.1
    exact nonweights_arrival arrived.live (tags.elim (fun eq => .inr (.inl eq)) (fun eq => .inr (.inr (.inr eq))))
  · rw [pc,show locTable.lookup 0x400fb8 = some .load from by decide] at vis
    exact nonweights_arrival vis.1.live (.inr (.inr (.inl rfl)))

/-- The chunk, key and counter at the WEIGHTS marker come from the same record.
The monitor either authorizes that particular plaintext write or sends FAIL. -/
theorem weights_marker_outcome {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400da8) :
    ∃ (kw : ByteArray) (keys : Keys) (j : Nat) (chunk : ByteArray), kw.size = 16 ∧ j < chunkCount ∧ chunk.size = chunkSize j + 16 ∧
      bytesAt s 0x4510a0 kw ∧ bytesAt s 0x4510c0 chunk ∧ s.regValue .r14 = BitVec.ofNat 64 chunk.size ∧
      bytesAt s 0x5510d8 (littleBytes 4 j) ∧ memLoad s.external 0x5510d8 32 = BitVec.ofNat 32 j ∧
      (monAt installed h).fileBytes = 0 ∧ (monAt installed h).session.pending.size < 8 ∧
      ((∃ plain, openChunk kw j chunk = some plain ∧ (monAt installed h).session.phase = .writing kw keys j ∧
          (monAt installed h).session.actions.back? = some (.writeModel j plain (j + 1 == chunkCount))) ∨
        (openChunk kw j chunk = none ∧ (monAt installed h).session.phase = .sending fail .paused)) := by
  have walk := FrameBoundary.trace inv (fun cut =>
    ⟨Kept.parts_of_src (Kept.src_prefix src cut),(Kept.src_prefix src cut).extra.session⟩)
  have vis := walk.live sel
  rw [show s.RIP.toNat = 0x400da8 by rw [pc]; rfl] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400da8 = some .weights from by decide] at vis
  obtain ⟨h0,s0,w0,chunk,since,valid,session,chunkAt,r14,state⟩ := vis.1.live
  have state0 := (since.static 0x5510e0 (.inr ⟨by omega,by omega⟩)).symm.trans state
  obtain ⟨kw0,keys0,n,phase,kwAt,kwSize,small,stored⟩ := record_weights since.record state0
  have size : chunk.size = chunkSize n + 16 := by rw [phase] at valid; simpa [lengthOk] using valid
  have four := Receive.littleBytes4_size n
  have kept := since.bytes stored (by omega) (fun i hi => .inr ⟨by omega,by omega⟩)
  have key := since.bytes kwAt (by omega) (fun i hi => .inl ⟨by omega,by omega⟩)
  have reads : Receiving (monAt installed h0).session.phase := by rw [phase]; constructor
  have dispatched := session.trans (dispatch_frame reads valid (by rw [size]; unfold chunkSize; split <;> decide))
  have empty : (monAt installed h).session.pending = .empty := by
    rw [dispatched]
    exact (privconst% ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol ProvableZdr.Gate.Contracts.Wire.dispatch_empty) reads _
  refine ⟨kw0,keys0,n,chunk,kwSize,small,size,key,chunkAt,r14,kept,
    Receive.weights_index_memLoad inv.endpoint.refined.machine sel small kept,
    since.fileBytes.trans (Receive.fileBytes_zero_when_receiving reads),by rw [empty]; decide,?_⟩
  cases opened : openChunk kw0 n chunk with
  | some plain =>
    obtain ⟨writes,action⟩ := Receive.step_weights_frame _ _ _ _ _ _ phase size opened
    exact .inl ⟨plain,rfl,session ▸ writes,session ▸ action⟩
  | none =>
    refine .inr ⟨rfl,?_⟩
    rw [dispatched,read_dispatch_eq]
    simp only [phase,opened]
    rfl

end ProvableZdr.Gate.Proof.Sub.KfProvenance
