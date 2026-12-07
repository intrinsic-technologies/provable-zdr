import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # Row `reqState`: from the REQ marker to the FAIL path

The backward closure of the FAIL path's three conditional jumps `0x40100a`, `0x40102b`,
`0x40105a`, anchored at the REQ/END marker `0x400e89` and restricted to what PID 1 can run under
the REQ arm's CALL `0x400e9d`: the arm `0x400e90 .. 0x400ea5`, `record_phase` and, from its CALL
`0x400020`, `gate_phase`'s prologue and REQ/END handler (`proPCs`, `reqPCs` of
`ReqArm`), with `gate_stop` from `0x40003e`. The 36 `dead` positions are the
other PCs of `gate_phase` that jump into the handler's exits; `ReqState.lean` proves them `Never`
from `ReqArm.RInv`. No bytes, no registers; no writer of the state byte is live. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Sub.Kept

/-- From the REQ marker to the FAIL path's jumps. -/
def reqState : Row where
  anchors := [⟨0x400e89, 0x400e89, []⟩]
  live := [
    ⟨0x400e90, 0x400ea5, []⟩,
    ⟨0x401005, 0x40105a, []⟩,
    ⟨0x400014, 0x400046, [0x400e9d]⟩,
    ⟨0x4011a0, 0x4012a8, [0x400020, 0x400e9d]⟩,
    ⟨0x4030e0, 0x40310c, [0x400020, 0x400e9d]⟩,
    ⟨0x4057dd, 0x4057f5, [0x400020, 0x400e9d]⟩,
    ⟨0x400047, 0x400082, [0x40003e, 0x400e9d]⟩]
  dead := [
    Span.at 0x4012bf [0x400020, 0x400e9d],
    Span.at 0x401367 [0x400020, 0x400e9d],
    Span.at 0x4013f8 [0x400020, 0x400e9d],
    Span.at 0x40145c [0x400020, 0x400e9d],
    Span.at 0x401dc0 [0x400020, 0x400e9d],
    Span.at 0x402a59 [0x400020, 0x400e9d],
    Span.at 0x402bda [0x400020, 0x400e9d],
    Span.at 0x402e00 [0x400020, 0x400e9d],
    Span.at 0x402e16 [0x400020, 0x400e9d],
    Span.at 0x402e4e [0x400020, 0x400e9d],
    Span.at 0x402e6f [0x400020, 0x400e9d],
    Span.at 0x402e90 [0x400020, 0x400e9d],
    Span.at 0x402eb2 [0x400020, 0x400e9d],
    Span.at 0x402f04 [0x400020, 0x400e9d],
    Span.at 0x402f18 [0x400020, 0x400e9d],
    Span.at 0x402f5f [0x400020, 0x400e9d],
    Span.at 0x402f6e [0x400020, 0x400e9d],
    Span.at 0x402f94 [0x400020, 0x400e9d],
    Span.at 0x402fa3 [0x400020, 0x400e9d],
    Span.at 0x402fbd [0x400020, 0x400e9d],
    Span.at 0x402fe0 [0x400020, 0x400e9d],
    Span.at 0x402fef [0x400020, 0x400e9d],
    Span.at 0x403015 [0x400020, 0x400e9d],
    Span.at 0x403024 [0x400020, 0x400e9d],
    Span.at 0x403037 [0x400020, 0x400e9d],
    Span.at 0x40305d [0x400020, 0x400e9d],
    Span.at 0x403073 [0x400020, 0x400e9d],
    Span.at 0x4030db [0x400020, 0x400e9d],
    Span.at 0x4031c5 [0x400020, 0x400e9d],
    Span.at 0x4031f7 [0x400020, 0x400e9d],
    Span.at 0x403200 [0x400020, 0x400e9d],
    Span.at 0x4032b5 [0x400020, 0x400e9d],
    Span.at 0x403a07 [0x400020, 0x400e9d],
    Span.at 0x403a4f [0x400020, 0x400e9d],
    Span.at 0x4057db [0x400020, 0x400e9d],
    Span.at 0x405d80 [0x400020, 0x400e9d]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reqState_closed : reqState.closed = true := by kept_closed reqState

end ProvableZdr.Gate.Proof.Pid1Entries.State
