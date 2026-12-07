import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameTrace
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkArrive

/-! # The bytes PID 1 read before the REQ/END entry

At the REQ/END entry `0x400e89` PID 1 has read one whole REQ or END record since the record point
`h0`. The read-section walk (`Pid1Entries.FrameBoundary.trace`, source-local) gives, in its clause
at `0x400e89` (`Pid1Entries.ReqAt`): the record's kind and length in `%r12` and `%r14`, its body
in the receive buffer, the gate's state byte, and the session as the result of dispatching the
record's frame from `h0`.

The walk's relations `Fed` and `Buffered` (`Pid1Entries/Parts.lean`) also carry the bytes PID 1
read from the session socket since `h0`: a selected instruction and an idle edge record no call
and read nothing (`reads_snoc_nocall`), and the read edge appends the bytes it copies to the
buffer (`ReadOutcome.data`, `rxc_of_obs`). `reqEntryReads` is the clause at `0x400e89` with that
equation stated on its own. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser Contracts.Reply

/-- The read-section walk's clause at the REQ/END entry, with the bytes read since the record
point: they are the encoding of the frame whose body is in the receive buffer. -/
theorem reqEntryReads {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : Control.selected s) (pc : s.RIP = 0x400e89) :
    ∃ (t : UInt8) (h0 : List Edge) (s0 : KernelState) (w0 : Cursor) (body : ByteArray),
      (t = 2 ∨ t = 6) ∧ s.regValue .r12 = BitVec.ofNat 64 t.toNat ∧
      Pid1Entries.Since h0 s0 w0 h s ∧
      lengthOk (monAt installed h0).session.phase t body.size = true ∧
      Pid1Entries.Fed h0 h (Frame.mk t body).encode ∧
      readsOf installed h = readsOf installed h0 ++ (Frame.mk t body).encode ∧
      bytesAt s 0x4510c0 body ∧ s.regValue .r14 = BitVec.ofNat 64 body.size ∧
      Control.gateByte s 0x5510e0 = some 3 := by
  have walk := Pid1Entries.FrameBoundary.trace inv fun cut =>
    ⟨Sub.Kept.parts_of_src (Sub.Kept.src_prefix src cut),
      (Sub.Kept.src_prefix src cut).extra.session⟩
  have vis := walk.live selected
  have at_ : s.RIP.toNat = 0x400e89 := by rw [pc]; rfl
  rw [at_] at vis
  unfold Pid1Entries.Vis at vis
  rw [show Pid1Entries.locTable.lookup 0x400e89 = some .request from by decide] at vis
  obtain ⟨⟨t, tags, kind, h0, s0, w0, body, since, valid, fed, bodyAt, len, state⟩, -⟩ := vis
  exact ⟨t, h0, s0, w0, body, tags, kind, since, valid, fed, fed.2, bodyAt, len, state⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
