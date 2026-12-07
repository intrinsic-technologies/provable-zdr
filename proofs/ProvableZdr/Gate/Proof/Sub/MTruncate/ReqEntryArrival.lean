import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntryCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkAll
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.Crypto.Word

/-! # K: the REQ frame at the REQ/END entry

PID 1 at the REQ/END arm's entry `0x400e89` with kind 2 in `r12d` has received, since the record
point `h0`, exactly one REQ frame: the session at `h0` was `.ready keys index`, the monitor's
session is the result of dispatching that frame, the 1048-byte body is in the receive buffer with
its length in `r14`, the keys and counter of `.ready keys index` are in BSS, and an active attempt,
if any, is fresh. This is `Launch.ReqEntryArrival`
(`Sub/Pid1OpenSites/Launch/StartOrigin.lean`).

`ReqEntryArrival` below is that definition's body, verbatim: it is restated here to keep the
import graph decoupled from `Proof.ReceiveReqReturn`; the two `Prop`s are
the same term, and `Launch.ReqEntryArrival` follows from `reqEntryArrival` by `id`.

It is the REQ/END entry's clause of the read-section walk (`Pid1Entries.Walk`, clause
`.request` at `0x400e89`: `ReqAt`): a REQ or END frame (kind in `r12`) has arrived in state 3 since
the record point. Kind 2 in `r12d` makes it REQ; state 3 at the record point (the static block is
unchanged since then, `Since.static`) makes the record point's phase `.ready keys index`
(`RecordMemory`), whose keys and counter bytes sit in the static block and so are still there;
`lengthOk` of kind 2 is a 1048-byte body; the fresh-attempt clause is `Since.fresh`.

`record_ready` and `reqEntryArrival_at` are in `ReqEntryCore.lean`, below the history induction.
`reqEntryArrival_of` takes the walk's four inputs; `reqEntryArrival` instantiates them with the
assembled suppliers. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntry
open Spec Spec.Gate LinuxUser Pid1Entries

/-- `Launch.ReqEntryArrival`, verbatim. -/
def ReqEntryArrival : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x400e89 → (s.regValue .r12).setWidth 32 = 2 →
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
        q.pipes = #[] ∧ q.inputClosed = false)

/-- K from the walk's inputs. -/
theorem reqEntryArrival_of (p : Premises) (idle : IdleFrame) (read : ReadEdge) (run : RunStep) :
    ReqEntryArrival := by
  intro h s w inv active pc low
  have vis := (walk_of_run p idle read run inv).live active
  have at_ : s.RIP.toNat = 0x400e89 := by rw [pc]; rfl
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400e89 = some .request from by decide] at vis
  exact reqEntryArrival_at vis.1 low

/-- **K.** At the REQ/END entry with kind 2, the REQ frame of this record has arrived. -/
theorem reqEntryArrival : ReqEntryArrival :=
  reqEntryArrival_of walkPremises idleFrame readEdge_holds (Walk.run walkPremises)

end ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntry
