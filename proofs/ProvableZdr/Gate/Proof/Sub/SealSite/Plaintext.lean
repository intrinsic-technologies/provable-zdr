import ProvableZdr.Gate.Proof.Sub.SealSite.PlainTail
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainNoChild
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainZero
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainHeader

/-! The reply plaintext at the seal call.

`replySealPlaintext` is assembled from

* `PlainMonitor.lean`: a waiting session keeps its sealed frame along edges on which PID 1
  completes no `read`, `open`, `wait4`, `kill` or `clock_nanosleep`;
* `PlainRows.lean`: the statement at one state (`Plain`) carried along a "kept since" row;
* `PlainTail.lean`: from the two joins (0x403a61, 0x405d66) to the seal call;
* `PlainNoChild.lean`: the step at the no-child join 0x403a61;
* `PlainZero.lean`: the record past its tag is zero at the tag store (the `memset` called at
  0x402bfc);
* `PlainView.lean`: PID 1's context and BSS across edges it does not run on, after the fork;
* `PlainHeader.lean`: the step at the child join 0x405d66, from the header's join at 0x405cf0.

Hypotheses of the lemma:

* Shared premises: `Receive.ReachedMachineInv`, `GateTransferCoverage`, `ReachedSource`.
* The "kept since" engine: `RowHolds` of the rows `Memset1`, `Prep`, `Hdr`, `F1`, `K` and `F2`.
  Each row passes `Row.closed`.
* Launch premise: `NoChildPhase`.
* Reply-index premise: `ReplyIndex`.
* Child-join premise: `ChildJoin` (the child path up to the header's join: `wait4`, the marker
  read, the read loop of either path). -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.CryptoBridge

/-- At the reply seal call the session waits to send the seal of the bytes in the frame buffer. -/
theorem replySealPlaintext (machine : Receive.ReachedMachineInv) (coverage : GateTransferCoverage)
    (source : ReachedSource) (memset : RowHolds Memset1) (prep : RowHolds Prep) (f1 : RowHolds F1)
    (hdr : RowHolds Hdr) (k : RowHolds K) (f2 : RowHolds F2) (phase : NoChildPhase)
    (index : ReplyIndex) (joined : ChildJoin)
    {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    ∃ keys r f m, (monAt installed h).session.phase = .waitingToReply keys w.next r f ∧
      sealRep keys w.next m = some f ∧ bytesAt s 0x5510f1 m :=
  replySealPlaintext_of_entries machine f1 (entry_noChild source (zeroed source memset) prep phase)
    (entry_child machine source hdr joined) k f2 coverage index inv sel pc

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
