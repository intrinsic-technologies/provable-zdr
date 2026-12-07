import ProvableZdr.Gate.Proof.ReceiveReq
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Carrier

/-! # Origin facts for `LaunchStarting`

`LaunchStarting` (`Launch/Interface.lean`) says that PID 1 at the launch header `0x400eb5` sees the
session in `.starting`. The proof (`Launch/StartWalk.lean`) walks forward from the REQ entry
`0x400e89` through `record_phase`, the decrypt call and its return, back to `0x400eb5`, and links the decrypt result to the monitor at the decrypt return. The main proof derives no site for a PC: every
`siteAt = …` fact is a premise handed down by `SiteEmission`. So the walk needs these origin facts.

* `RequestWindowSite` (O1): the state before the launch header is still at
  the REQ/END site.
* `ReadCheckSite` (O2): the body-read count check is at the read-frame site.
* `ReqEntryArrival` (K): at the REQ entry, the REQ frame of this record has
  arrived since the record point (`Pid1Entries.Since`, as in `Pid1Entries.Arrival 2 3`). The
  session before it was `.ready keys index`, and the monitor's session is the result of
  dispatching exactly that frame. The body is in the receive buffer with its length in `r14`.
  The key and counter of `.ready keys index` are in BSS. An active attempt, if any, is fresh.

K is what the walk consumes. O2 is the site fact that K's proof is expected to use at the read
check. The walk carries the body, key and counter bytes from the REQ entry to the decrypt call.
At the counter check `0x4011dc` it gets `body.extract 0 8 = Hpke.be 8 index`. At the decrypt
return, `Receive.record_open_history` and `Receive.request_wire_result` (with the empty pending
buffer) then link the AES result to the monitor's session. The fresh-attempt clause gives
`LaunchFresh`: when the session turns `.starting`, `feed` sets `active := some attempts.size` and
pushes `{beginAt := pos}`, so the active attempt has no pipes and an open input.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser

/-- O1. PID 1 at the `je` before the launch header has not left the REQ/END site: the last site
header it passed is the record entry `0x400e89`. -/
def RequestWindowSite : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x400eaf → siteAt h s = .request ∨ siteAt h s = .finish

/-- K (Arrival form). At the REQ entry (`0x400e89` with kind 2 in `r12d`), the REQ frame of this
record has arrived since the record point `h0`, where the session was `.ready keys index`. The
monitor's session is the result of dispatching exactly that frame. The 1048-byte body is in the
receive buffer with its length in `r14`. The key and counter bytes of `.ready keys index` are in
BSS. An active attempt, if any, has no pipes and an open input. -/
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

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
