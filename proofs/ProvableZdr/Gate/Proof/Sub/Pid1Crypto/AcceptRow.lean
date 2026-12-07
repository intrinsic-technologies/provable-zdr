import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # The ATTEST encoder row

`acceptRow`: from the acceptance target `0x402d20` to the NSM ioctl SYSCALL `0x4000f6`, PID 1
runs the CBOR encoder (`0x402d28..0x402efc`, the copy helpers and the `tstr`/`bstr` encoders
under their CALL sites) and the ioctl wrapper under `0x402efc`. The live positions are the
forward closure of `0x402d20` (error branches to `0x4057dd` exit the row); it contains no other
SYSCALL and no crypto CALL. The row has no registers and no bytes: its content is
`Row.Since` itself, the last step at `0x402d20` and PID 1's positions since. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Crypto
open Spec Spec.Gate LinuxUser Sub.Kept

def acceptLive : List Span := [
  ⟨0x402d28, 0x402efc, []⟩,
  ⟨0x4067f0, 0x40681e, [0x402d35]⟩,
  ⟨0x4066d0, 0x406714, [0x402d90]⟩,
  ⟨0x4063b0, 0x406407, [0x402df9]⟩,
  ⟨0x4063b0, 0x406407, [0x402e47]⟩,
  ⟨0x406520, 0x406577, [0x402e68]⟩,
  ⟨0x4063b0, 0x406407, [0x402e89]⟩,
  ⟨0x406520, 0x406577, [0x402eab]⟩,
  ⟨0x4000e0, 0x4000f6, []⟩,
  ⟨0x406410, 0x406516, [0x4063c6,0x402df9]⟩,
  ⟨0x406410, 0x406516, [0x4063c6,0x402e47]⟩,
  ⟨0x406410, 0x406516, [0x4063c6,0x402e89]⟩,
  ⟨0x4067f0, 0x40681e, [0x4063f0,0x402df9]⟩,
  ⟨0x4067f0, 0x40681e, [0x4063f0,0x402e47]⟩,
  ⟨0x4067f0, 0x40681e, [0x4063f0,0x402e89]⟩,
  ⟨0x406410, 0x406516, [0x406536,0x402e68]⟩,
  ⟨0x406410, 0x406516, [0x406536,0x402eab]⟩,
  ⟨0x4067f0, 0x40681e, [0x406560,0x402e68]⟩,
  ⟨0x4067f0, 0x40681e, [0x406560,0x402eab]⟩
]

def acceptRow : Row where
  anchors := [Span.at 0x402d20 []]
  live := acceptLive

set_option maxRecDepth 65536

theorem accept_l0 : liveOK acceptRow ⟨0x402d28, 0x402efc, []⟩ = true := by decide +kernel
theorem accept_l1 : liveOK acceptRow ⟨0x4067f0, 0x40681e, [0x402d35]⟩ = true := by decide +kernel
theorem accept_l2 : liveOK acceptRow ⟨0x4066d0, 0x406714, [0x402d90]⟩ = true := by decide +kernel
theorem accept_l3 : liveOK acceptRow ⟨0x4063b0, 0x406407, [0x402df9]⟩ = true := by decide +kernel
theorem accept_l4 : liveOK acceptRow ⟨0x4063b0, 0x406407, [0x402e47]⟩ = true := by decide +kernel
theorem accept_l5 : liveOK acceptRow ⟨0x406520, 0x406577, [0x402e68]⟩ = true := by decide +kernel
theorem accept_l6 : liveOK acceptRow ⟨0x4063b0, 0x406407, [0x402e89]⟩ = true := by decide +kernel
theorem accept_l7 : liveOK acceptRow ⟨0x406520, 0x406577, [0x402eab]⟩ = true := by decide +kernel
theorem accept_l8 : liveOK acceptRow ⟨0x4000e0, 0x4000f6, []⟩ = true := by decide +kernel
theorem accept_l9 : liveOK acceptRow ⟨0x406410, 0x406516, [0x4063c6,0x402df9]⟩ = true := by decide +kernel
theorem accept_l10 : liveOK acceptRow ⟨0x406410, 0x406516, [0x4063c6,0x402e47]⟩ = true := by decide +kernel
theorem accept_l11 : liveOK acceptRow ⟨0x406410, 0x406516, [0x4063c6,0x402e89]⟩ = true := by decide +kernel
theorem accept_l12 : liveOK acceptRow ⟨0x4067f0, 0x40681e, [0x4063f0,0x402df9]⟩ = true := by decide +kernel
theorem accept_l13 : liveOK acceptRow ⟨0x4067f0, 0x40681e, [0x4063f0,0x402e47]⟩ = true := by decide +kernel
theorem accept_l14 : liveOK acceptRow ⟨0x4067f0, 0x40681e, [0x4063f0,0x402e89]⟩ = true := by decide +kernel
theorem accept_l15 : liveOK acceptRow ⟨0x406410, 0x406516, [0x406536,0x402e68]⟩ = true := by decide +kernel
theorem accept_l16 : liveOK acceptRow ⟨0x406410, 0x406516, [0x406536,0x402eab]⟩ = true := by decide +kernel
theorem accept_l17 : liveOK acceptRow ⟨0x4067f0, 0x40681e, [0x406560,0x402e68]⟩ = true := by decide +kernel
theorem accept_l18 : liveOK acceptRow ⟨0x4067f0, 0x40681e, [0x406560,0x402eab]⟩ = true := by decide +kernel
theorem accept_a : acceptRow.anchors.all anchorOK = true := by decide +kernel

theorem accept_live : acceptRow.live.all (liveOK acceptRow) = true := by
  rw [show acceptRow.live = acceptLive from rfl]
  simp only [acceptLive, List.all_cons, List.all_nil, Bool.and_true, accept_l0, accept_l1, accept_l2, accept_l3, accept_l4, accept_l5, accept_l6, accept_l7, accept_l8, accept_l9, accept_l10, accept_l11, accept_l12, accept_l13, accept_l14, accept_l15, accept_l16, accept_l17, accept_l18]

theorem accept_closed : acceptRow.closed = true := by
  unfold Row.closed
  rw [accept_live, accept_a]
  decide

theorem accept_holds {h s w} (inv : Invariant installed h s w) : acceptRow.Holds h s :=
  Row.holds_regs acceptRow accept_closed (fun _ mem => by simp [acceptRow] at mem) rfl
    (fun _ mem => by simp [acceptRow] at mem) inv

/-- No live or anchor position of the row contains `pc`. -/
theorem accept_off {pc : Nat} (off : (acceptLive ++ acceptRow.anchors).all (fun p => !(p.lo ≤ pc && pc ≤ p.hi)) = true)
    {h ctx} (on : ∃ p ∈ acceptRow.live ++ acceptRow.anchors, onSpan h ctx p) (rip : ctx.RIP.toNat = pc) : False := by
  obtain ⟨p, mem, lo, hi, _⟩ := on
  have k := List.all_eq_true.mp off p mem
  rw [rip] at lo hi
  simp [lo, hi] at k

end ProvableZdr.Gate.Proof.Sub.Pid1Crypto
