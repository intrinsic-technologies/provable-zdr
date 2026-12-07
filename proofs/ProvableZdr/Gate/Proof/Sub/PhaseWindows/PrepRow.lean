import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # The prepare code as a "kept since" row

`prepRow` is the backward closure of the "kept since" engine from the clock header `0x4036db`
under the launch's two frames (`gate_phase` called at `0x400020` from `record_phase`, called at
`0x400eca` from the launch caller), stopped at the launch header `0x400eb5`. It keeps no register
and no byte: `Row.Holds` says that PID 1 at a position of the prepare code made its last step at
the launch header earlier and has stayed in the prepare code since, without another step there.

The live spans: the launch caller after the header, `record_phase` up to its call of
`gate_phase`, the `gate_phase` prologue and dispatch, the three stretches of the prepare arm up to
the clock header, and the callees of the prepare arm (`memset` twice, `pipe2` three times, the
input `write` and the input `close`). No site header other than the clock header lies in a live
span (`prepRow_headers`). -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Sub.Kept

def prepRow : Row where
  anchors := [⟨0x400eb5, 0x400eb5, []⟩]
  live := [⟨0x400ebc, 0x400eca, []⟩, ⟨0x400014, 0x400020, [0x400eca]⟩,
    ⟨0x4011a0, 0x4011ba, [0x400020, 0x400eca]⟩, ⟨0x4012ad, 0x4012b3, [0x400020, 0x400eca]⟩,
    ⟨0x402bdf, 0x402d1b, [0x400020, 0x400eca]⟩, ⟨0x4032c7, 0x403415, [0x400020, 0x400eca]⟩,
    ⟨0x4036a8, 0x4036db, [0x400020, 0x400eca]⟩,
    ⟨0x4066d0, 0x406714, [0x402bfc, 0x400020, 0x400eca]⟩,
    ⟨0x400100, 0x400117, [0x402c16, 0x400020, 0x400eca]⟩,
    ⟨0x400100, 0x400117, [0x402c2e, 0x400020, 0x400eca]⟩,
    ⟨0x400100, 0x400117, [0x402c3f, 0x400020, 0x400eca]⟩,
    ⟨0x4066d0, 0x406714, [0x402c62, 0x400020, 0x400eca]⟩,
    ⟨0x400160, 0x400170, [0x403379, 0x400020, 0x400eca]⟩,
    ⟨0x400220, 0x400234, [0x403409, 0x400020, 0x400eca]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prepRow_closed : prepRow.closed = true := by kept_closed prepRow

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
