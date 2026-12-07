import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.ChainTable

/-! # The saved `rbx` words of `gate_phase`'s callees

`gate_phase` runs on the fixed stack, so each callee's `push %rbx` writes a fixed word. One row
per word, anchored at the pushes that write it (one callee at several call chains, or two
callees with the same frame), live from the push to the matching `pop %rbx`:
* `0x4479a8`: the cbor encoders `0x4063b0` and `0x406520`;
* `0x4479b0`: `0x406060`;
* `0x4479b8`: `0x406310`;
* `0x4479c0`: `0x4062b0`.
`memcmp`'s word `0x4479a0` is `Pid1Entries.Phase.slotRow`.

The cbor head decoder `0x405e70` stores through the caller's out pointer; the table lists one
object per caller, and two of them overlap the words of `0x406060` and `0x406310`. Those eight
stores are by hand (`chainTableOK`): at the row's spans the innermost CALL is known. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.Session
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

/-! ### The rows -/

def slot4479a8Live : List Span := [
  ⟨0x4063b7, 0x406400, [0x402df9]⟩,
  ⟨0x4063b7, 0x406400, [0x402e47]⟩,
  ⟨0x406527, 0x406570, [0x402e68]⟩,
  ⟨0x4063b7, 0x406400, [0x402e89]⟩,
  ⟨0x406527, 0x406570, [0x402eab]⟩,
  ⟨0x406410, 0x406516, [0x4063c6, 0x402df9]⟩,
  ⟨0x406410, 0x406516, [0x4063c6, 0x402e47]⟩,
  ⟨0x406410, 0x406516, [0x4063c6, 0x402e89]⟩,
  ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402df9]⟩,
  ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402e47]⟩,
  ⟨0x4067f0, 0x40681e, [0x4063f0, 0x402e89]⟩,
  ⟨0x406410, 0x406516, [0x406536, 0x402e68]⟩,
  ⟨0x406410, 0x406516, [0x406536, 0x402eab]⟩,
  ⟨0x4067f0, 0x40681e, [0x406560, 0x402e68]⟩,
  ⟨0x4067f0, 0x40681e, [0x406560, 0x402eab]⟩]

def slot4479a8Row : Row where
  anchors := [Span.at 0x4063b6 [0x402df9], Span.at 0x4063b6 [0x402e47], Span.at 0x4063b6 [0x402e89],
      Span.at 0x406526 [0x402e68], Span.at 0x406526 [0x402eab]]
  live := slot4479a8Live
  bytes := [(0x4479a8, 0x4479b0)]

def slot4479b0Live : List Span := [
  ⟨0x406064, 0x4060b9, [0x402f84]⟩,
  ⟨0x4060be, 0x406299, [0x402f84]⟩,
  ⟨0x406064, 0x4060b9, [0x403005]⟩,
  ⟨0x4060be, 0x406299, [0x403005]⟩,
  ⟨0x405e70, 0x405ffb, [0x406073, 0x402f84]⟩,
  ⟨0x405e70, 0x405ffb, [0x406073, 0x403005]⟩,
  ⟨0x406010, 0x40604a, [0x405f35, 0x406073, 0x402f84]⟩,
  ⟨0x406010, 0x40604a, [0x405f35, 0x406073, 0x403005]⟩,
  ⟨0x406010, 0x40604a, [0x405f6f, 0x406073, 0x402f84]⟩,
  ⟨0x406010, 0x40604a, [0x405f6f, 0x406073, 0x403005]⟩,
  ⟨0x406010, 0x40604a, [0x405fa8, 0x406073, 0x402f84]⟩,
  ⟨0x406010, 0x40604a, [0x405fa8, 0x406073, 0x403005]⟩]

def slot4479b0Row : Row where
  anchors := [Span.at 0x406063 [0x402f84], Span.at 0x406063 [0x403005]]
  live := slot4479b0Live
  byHand := [0x405ebc, 0x405ebf, 0x405ed1, 0x405ed5, 0x405f1e, 0x405fdd, 0x405fe3, 0x405ff7]
  bytes := [(0x4479b0, 0x4479b8)]

def slot4479b8Live : List Span := [
  ⟨0x406313, 0x40635c, [0x40304d]⟩,
  ⟨0x406360, 0x406398, [0x40304d]⟩,
  ⟨0x405e70, 0x405ffb, [0x406320, 0x40304d]⟩,
  ⟨0x406010, 0x40604a, [0x405f35, 0x406320, 0x40304d]⟩,
  ⟨0x406010, 0x40604a, [0x405f6f, 0x406320, 0x40304d]⟩,
  ⟨0x406010, 0x40604a, [0x405fa8, 0x406320, 0x40304d]⟩]

def slot4479b8Row : Row where
  anchors := [Span.at 0x406312 [0x40304d]]
  live := slot4479b8Live
  byHand := [0x405ebc, 0x405ebf, 0x405ed1, 0x405ed5, 0x405f1e, 0x405fdd, 0x405fe3, 0x405ff7]
  bytes := [(0x4479b8, 0x4479c0)]

def slot4479c0Live : List Span := [
  ⟨0x4062b1, 0x4062f5, [0x402f52]⟩,
  ⟨0x4062f7, 0x406303, [0x402f52]⟩,
  ⟨0x4062b1, 0x4062f5, [0x402fd3]⟩,
  ⟨0x4062f7, 0x406303, [0x402fd3]⟩,
  ⟨0x405e70, 0x405ffb, [0x4062bd, 0x402f52]⟩,
  ⟨0x405e70, 0x405ffb, [0x4062bd, 0x402fd3]⟩,
  ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd, 0x402f52]⟩,
  ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd, 0x402fd3]⟩,
  ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd, 0x402f52]⟩,
  ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd, 0x402fd3]⟩,
  ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd, 0x402f52]⟩,
  ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd, 0x402fd3]⟩]

def slot4479c0Row : Row where
  anchors := [Span.at 0x4062b0 [0x402f52], Span.at 0x4062b0 [0x402fd3]]
  live := slot4479c0Live
  bytes := [(0x4479c0, 0x4479c8)]

/-! ### Closure, one kernel check per span -/

set_option maxRecDepth 65536

theorem slot4479a8_l0 : liveOK slot4479a8Row ⟨0x4063b7, 0x406400,
    [0x402df9]⟩ = true := by decide +kernel
theorem slot4479a8_l1 : liveOK slot4479a8Row ⟨0x4063b7, 0x406400,
    [0x402e47]⟩ = true := by decide +kernel
theorem slot4479a8_l2 : liveOK slot4479a8Row ⟨0x406527, 0x406570,
    [0x402e68]⟩ = true := by decide +kernel
theorem slot4479a8_l3 : liveOK slot4479a8Row ⟨0x4063b7, 0x406400,
    [0x402e89]⟩ = true := by decide +kernel
theorem slot4479a8_l4 : liveOK slot4479a8Row ⟨0x406527, 0x406570,
    [0x402eab]⟩ = true := by decide +kernel
theorem slot4479a8_l5 : liveOK slot4479a8Row ⟨0x406410, 0x406516, [0x4063c6,
    0x402df9]⟩ = true := by decide +kernel
theorem slot4479a8_l6 : liveOK slot4479a8Row ⟨0x406410, 0x406516, [0x4063c6,
    0x402e47]⟩ = true := by decide +kernel
theorem slot4479a8_l7 : liveOK slot4479a8Row ⟨0x406410, 0x406516, [0x4063c6,
    0x402e89]⟩ = true := by decide +kernel
theorem slot4479a8_l8 : liveOK slot4479a8Row ⟨0x4067f0, 0x40681e, [0x4063f0,
    0x402df9]⟩ = true := by decide +kernel
theorem slot4479a8_l9 : liveOK slot4479a8Row ⟨0x4067f0, 0x40681e, [0x4063f0,
    0x402e47]⟩ = true := by decide +kernel
theorem slot4479a8_l10 : liveOK slot4479a8Row ⟨0x4067f0, 0x40681e, [0x4063f0,
    0x402e89]⟩ = true := by decide +kernel
theorem slot4479a8_l11 : liveOK slot4479a8Row ⟨0x406410, 0x406516, [0x406536,
    0x402e68]⟩ = true := by decide +kernel
theorem slot4479a8_l12 : liveOK slot4479a8Row ⟨0x406410, 0x406516, [0x406536,
    0x402eab]⟩ = true := by decide +kernel
theorem slot4479a8_l13 : liveOK slot4479a8Row ⟨0x4067f0, 0x40681e, [0x406560,
    0x402e68]⟩ = true := by decide +kernel
theorem slot4479a8_l14 : liveOK slot4479a8Row ⟨0x4067f0, 0x40681e, [0x406560,
    0x402eab]⟩ = true := by decide +kernel
theorem slot4479a8_a : slot4479a8Row.anchors.all anchorOK = true := by decide +kernel

theorem slot4479a8_live : slot4479a8Row.live.all (liveOK slot4479a8Row) = true := by
  rw [show slot4479a8Row.live = slot4479a8Live from rfl]
  simp only [slot4479a8Live, List.all_cons, List.all_nil, Bool.and_true,
    slot4479a8_l0, slot4479a8_l1, slot4479a8_l2, slot4479a8_l3, slot4479a8_l4, slot4479a8_l5,
        slot4479a8_l6, slot4479a8_l7, slot4479a8_l8, slot4479a8_l9, slot4479a8_l10, slot4479a8_l11,
        slot4479a8_l12, slot4479a8_l13, slot4479a8_l14]

theorem slot4479b0_l0 : liveOK slot4479b0Row ⟨0x406064, 0x4060b9,
    [0x402f84]⟩ = true := by decide +kernel
theorem slot4479b0_l1 : liveOK slot4479b0Row ⟨0x4060be, 0x406299,
    [0x402f84]⟩ = true := by decide +kernel
theorem slot4479b0_l2 : liveOK slot4479b0Row ⟨0x406064, 0x4060b9,
    [0x403005]⟩ = true := by decide +kernel
theorem slot4479b0_l3 : liveOK slot4479b0Row ⟨0x4060be, 0x406299,
    [0x403005]⟩ = true := by decide +kernel
theorem slot4479b0_l4 : liveOK slot4479b0Row ⟨0x405e70, 0x405ffb, [0x406073,
    0x402f84]⟩ = true := by decide +kernel
theorem slot4479b0_l5 : liveOK slot4479b0Row ⟨0x405e70, 0x405ffb, [0x406073,
    0x403005]⟩ = true := by decide +kernel
theorem slot4479b0_l6 : liveOK slot4479b0Row ⟨0x406010, 0x40604a, [0x405f35, 0x406073,
    0x402f84]⟩ = true := by decide +kernel
theorem slot4479b0_l7 : liveOK slot4479b0Row ⟨0x406010, 0x40604a, [0x405f35, 0x406073,
    0x403005]⟩ = true := by decide +kernel
theorem slot4479b0_l8 : liveOK slot4479b0Row ⟨0x406010, 0x40604a, [0x405f6f, 0x406073,
    0x402f84]⟩ = true := by decide +kernel
theorem slot4479b0_l9 : liveOK slot4479b0Row ⟨0x406010, 0x40604a, [0x405f6f, 0x406073,
    0x403005]⟩ = true := by decide +kernel
theorem slot4479b0_l10 : liveOK slot4479b0Row ⟨0x406010, 0x40604a, [0x405fa8, 0x406073,
    0x402f84]⟩ = true := by decide +kernel
theorem slot4479b0_l11 : liveOK slot4479b0Row ⟨0x406010, 0x40604a, [0x405fa8, 0x406073,
    0x403005]⟩ = true := by decide +kernel
theorem slot4479b0_a : slot4479b0Row.anchors.all anchorOK = true := by decide +kernel
theorem slot4479b0_hand : slot4479b0Row.byHand.all
    (fun pc => ReleasePC.reached pc && chainTableOK slot4479b0Row pc) = true := by decide +kernel

theorem slot4479b0_live : slot4479b0Row.live.all (liveOK slot4479b0Row) = true := by
  rw [show slot4479b0Row.live = slot4479b0Live from rfl]
  simp only [slot4479b0Live, List.all_cons, List.all_nil, Bool.and_true,
    slot4479b0_l0, slot4479b0_l1, slot4479b0_l2, slot4479b0_l3, slot4479b0_l4, slot4479b0_l5,
        slot4479b0_l6, slot4479b0_l7, slot4479b0_l8, slot4479b0_l9, slot4479b0_l10, slot4479b0_l11]

theorem slot4479b8_l0 : liveOK slot4479b8Row ⟨0x406313, 0x40635c,
    [0x40304d]⟩ = true := by decide +kernel
theorem slot4479b8_l1 : liveOK slot4479b8Row ⟨0x406360, 0x406398,
    [0x40304d]⟩ = true := by decide +kernel
theorem slot4479b8_l2 : liveOK slot4479b8Row ⟨0x405e70, 0x405ffb, [0x406320,
    0x40304d]⟩ = true := by decide +kernel
theorem slot4479b8_l3 : liveOK slot4479b8Row ⟨0x406010, 0x40604a, [0x405f35, 0x406320,
    0x40304d]⟩ = true := by decide +kernel
theorem slot4479b8_l4 : liveOK slot4479b8Row ⟨0x406010, 0x40604a, [0x405f6f, 0x406320,
    0x40304d]⟩ = true := by decide +kernel
theorem slot4479b8_l5 : liveOK slot4479b8Row ⟨0x406010, 0x40604a, [0x405fa8, 0x406320,
    0x40304d]⟩ = true := by decide +kernel
theorem slot4479b8_a : slot4479b8Row.anchors.all anchorOK = true := by decide +kernel
theorem slot4479b8_hand : slot4479b8Row.byHand.all
    (fun pc => ReleasePC.reached pc && chainTableOK slot4479b8Row pc) = true := by decide +kernel

theorem slot4479b8_live : slot4479b8Row.live.all (liveOK slot4479b8Row) = true := by
  rw [show slot4479b8Row.live = slot4479b8Live from rfl]
  simp only [slot4479b8Live, List.all_cons, List.all_nil, Bool.and_true,
    slot4479b8_l0, slot4479b8_l1, slot4479b8_l2, slot4479b8_l3, slot4479b8_l4, slot4479b8_l5]

theorem slot4479c0_l0 : liveOK slot4479c0Row ⟨0x4062b1, 0x4062f5,
    [0x402f52]⟩ = true := by decide +kernel
theorem slot4479c0_l1 : liveOK slot4479c0Row ⟨0x4062f7, 0x406303,
    [0x402f52]⟩ = true := by decide +kernel
theorem slot4479c0_l2 : liveOK slot4479c0Row ⟨0x4062b1, 0x4062f5,
    [0x402fd3]⟩ = true := by decide +kernel
theorem slot4479c0_l3 : liveOK slot4479c0Row ⟨0x4062f7, 0x406303,
    [0x402fd3]⟩ = true := by decide +kernel
theorem slot4479c0_l4 : liveOK slot4479c0Row ⟨0x405e70, 0x405ffb, [0x4062bd,
    0x402f52]⟩ = true := by decide +kernel
theorem slot4479c0_l5 : liveOK slot4479c0Row ⟨0x405e70, 0x405ffb, [0x4062bd,
    0x402fd3]⟩ = true := by decide +kernel
theorem slot4479c0_l6 : liveOK slot4479c0Row ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd,
    0x402f52]⟩ = true := by decide +kernel
theorem slot4479c0_l7 : liveOK slot4479c0Row ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd,
    0x402fd3]⟩ = true := by decide +kernel
theorem slot4479c0_l8 : liveOK slot4479c0Row ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd,
    0x402f52]⟩ = true := by decide +kernel
theorem slot4479c0_l9 : liveOK slot4479c0Row ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd,
    0x402fd3]⟩ = true := by decide +kernel
theorem slot4479c0_l10 : liveOK slot4479c0Row ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd,
    0x402f52]⟩ = true := by decide +kernel
theorem slot4479c0_l11 : liveOK slot4479c0Row ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd,
    0x402fd3]⟩ = true := by decide +kernel
theorem slot4479c0_a : slot4479c0Row.anchors.all anchorOK = true := by decide +kernel

theorem slot4479c0_live : slot4479c0Row.live.all (liveOK slot4479c0Row) = true := by
  rw [show slot4479c0Row.live = slot4479c0Live from rfl]
  simp only [slot4479c0Live, List.all_cons, List.all_nil, Bool.and_true,
    slot4479c0_l0, slot4479c0_l1, slot4479c0_l2, slot4479c0_l3, slot4479c0_l4, slot4479c0_l5,
        slot4479c0_l6, slot4479c0_l7, slot4479c0_l8, slot4479c0_l9, slot4479c0_l10, slot4479c0_l11]

theorem slot4479a8_closed : slot4479a8Row.closed = true := by
  unfold Row.closed
  rw [slot4479a8_live, slot4479a8_a]
  decide

theorem slot4479b0_closed : slot4479b0Row.closed = true := by
  unfold Row.closed
  rw [slot4479b0_live, slot4479b0_a]
  decide

theorem slot4479b8_closed : slot4479b8Row.closed = true := by
  unfold Row.closed
  rw [slot4479b8_live, slot4479b8_a]
  decide

theorem slot4479c0_closed : slot4479c0Row.closed = true := by
  unfold Row.closed
  rw [slot4479c0_live, slot4479c0_a]
  decide

end ProvableZdr.Gate.Proof.Sub.Kept.Session
