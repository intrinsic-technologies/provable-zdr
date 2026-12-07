import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc

/-! # The session base on the phase error path -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.Session
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc (ctxOf here_of anchor_step)

def errLive : List Span :=
  [⟨0x403400, 0x403415, []⟩, ⟨0x4036a8, 0x40375b, []⟩, ⟨0x40398d, 0x4039a1, []⟩,
    ⟨0x400220, 0x400234, [0x403409]⟩, ⟨0x400310, 0x40032a, [0x4036db]⟩,
    ⟨0x400280, 0x400297, [0x40399c]⟩]

def errRow : Row where
  anchors := [Span.at 0x402c21 [], Span.at 0x402c36 [], Span.at 0x402c47 [], Span.at 0x4033e9 [],
    Span.at 0x4033f6 []]
  live := errLive
  regs := [.rbx]

theorem err_l0 : liveOK errRow ⟨0x403400, 0x403415, []⟩ = true := by decide +kernel
theorem err_l1 : liveOK errRow ⟨0x4036a8, 0x40375b, []⟩ = true := by decide +kernel
theorem err_l2 : liveOK errRow ⟨0x40398d, 0x4039a1, []⟩ = true := by decide +kernel
theorem err_l3 : liveOK errRow ⟨0x400220, 0x400234, [0x403409]⟩ = true := by decide +kernel
theorem err_l4 : liveOK errRow ⟨0x400310, 0x40032a, [0x4036db]⟩ = true := by decide +kernel
theorem err_l5 : liveOK errRow ⟨0x400280, 0x400297, [0x40399c]⟩ = true := by decide +kernel
theorem err_a : errRow.anchors.all anchorOK = true := by decide +kernel

theorem err_live : errRow.live.all (liveOK errRow) = true := by
  rw [show errRow.live = errLive from rfl]
  simp only [errLive, List.all_cons, List.all_nil, Bool.and_true,
    err_l0, err_l1, err_l2, err_l3, err_l4, err_l5]

theorem err_closed : errRow.closed = true := by
  unfold Row.closed
  rw [err_live, err_a]
  decide

theorem err_anchors : [0x402c21, 0x402c36, 0x402c47, 0x4033e9, 0x4033f6].all (fun q =>
    regsOK errRow q && rbxRow.live.any (fun p => p.chain.isEmpty && p.has q)) = true := by
  decide +kernel

theorem err_holds_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) :
    errRow.Holds h s :=
  Row.holds_regs_src errRow err_closed (fun _ mem => by simp [errRow] at mem) rfl
    (fun _ mem => by simp [errRow] at mem) inv sf

/-- `rbx = 0x44e040` on `errRow`. -/
theorem rbx_err_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) {ctx}
    (here : Here s ctx)
    (on : ∃ p ∈ errRow.live, onSpan h ctx p) : ctx.get .rbx = 0x44e040 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := err_holds_src inv sf ctx here on
  rw [regs .rbx (by simp [errRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · have q : e0.before.RIP.toNat ∈ [0x402c21, 0x402c36, 0x402c47, 0x4033e9, 0x4033f6] := by
      simp only [errRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
      change p.lo ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ p.hi at hi
      rcases pmem with rfl | rfl | rfl | rfl | rfl <;> simp only [Span.at] at lo hi <;> simp <;> omega
    have k := List.all_eq_true.mp err_anchors _ q
    rw [Bool.and_eq_true] at k
    obtain ⟨ok, span⟩ := k
    obtain ⟨p', pm, pok⟩ := List.any_eq_true.mp span
    rw [Bool.and_eq_true, List.isEmpty_iff, Span.has_iff] at pok
    obtain ⟨nil, plo, phi⟩ := pok
    rw [own_regs ok inv0 sel0 rfl step .rbx (by simp [errRow])]
    exact Src.rbx_at _ (Nat.le_refl _) inv0 (src_prefix sf eq) (ctxOf e0.before) (here_of sel0)
      ⟨p', pm, plo, phi, by rw [nil]; exact List.nil_prefix⟩
  · simp [errRow] at pmem

end ProvableZdr.Gate.Proof.Sub.Kept.Session
