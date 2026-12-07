import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReqStateRow

/-! # Row `launchServe`: from the REQ marker to the launch call

Copy of `ReqStateRow.lean`'s `reqState`, with the REQ arm's live span running on to
`0x400ec8` (the instruction before the launch call `0x400eca`) instead of stopping at the `js` to
the FAIL path `0x400ea5`, and without the FAIL path's span. Anchored at the REQ/END marker
`0x400e89`, restricted to what PID 1 can run under the REQ arm's CALL `0x400e9d`: the arm
`0x400e90 .. 0x400ec8`, `record_phase` and, from its CALL `0x400020`, `gate_phase`'s prologue and
REQ/END handler (`proPCs`, `reqPCs` of `ReqArm`), with `gate_stop` from
`0x40003e`. The backward closure of `0x400ec8` has the same 36 dead positions as `reqState`
(`dead := reqState.dead`; `State.dead_never` proves them `Never`).

The row keeps the serving bytes: the request and reply keys `[0x451060, 0x451080)` and the
counter `[0x5510d0, 0x5510d8)`. No live span holds a SYSCALL; the only crypto CALL is the in-place
AES-GCM open `0x401256`. The only stores the census does not place off the bytes are the
decrypt-failure wipe `0x401270`, `0x401280 .. 0x40129b` (`byHand`; `Serving.lean` bounds them by
the premise `WipeBelowCounter`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Serving
open Sub.Kept

/-- The decrypt-failure wipe's stores (`PhaseLoops.Decrypt.storePCs`). -/
def wipePCs : List Nat :=
  [0x401270, 0x401280, 0x401283, 0x401287, 0x40128b, 0x40128f, 0x401293, 0x401297, 0x40129b]

/-- From the REQ marker to the launch call, keeping the keys and the counter. -/
def launchServe : Row where
  anchors := [⟨0x400e89, 0x400e89, []⟩]
  live := [
    ⟨0x400e90, 0x400ec8, []⟩,
    ⟨0x400014, 0x400046, [0x400e9d]⟩,
    ⟨0x4011a0, 0x4012a8, [0x400020, 0x400e9d]⟩,
    ⟨0x4030e0, 0x40310c, [0x400020, 0x400e9d]⟩,
    ⟨0x4057dd, 0x4057f5, [0x400020, 0x400e9d]⟩,
    ⟨0x400047, 0x400082, [0x40003e, 0x400e9d]⟩]
  dead := State.reqState.dead
  bytes := [(0x451060, 0x451080), (0x5510d0, 0x5510d8)]
  byHand := wipePCs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem launchServe_closed : launchServe.closed = true := by kept_closed launchServe

end ProvableZdr.Gate.Proof.Pid1Entries.Serving
