import ProvableZdr.Gate.Proof.Sub.Kept.SessionErrCore
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Proof.Sub.Kept.FdStep

/-! # `rbx` on `gate_phase`'s reap-error path

The child-exit arm `0x4036a8 .. 0x40375b` jumps to `0x40398d` on a clock or overflow error, which
reaps the child (`wait4` wrapper at `0x40399c`) and clears the child slot with
`mov QWORD PTR [rbx+0x3058],0x0` at `0x4039a1`. `Session.rbxRow` does not cover this path.
`errRow` does: it is the backward closure of `0x4039a1`, cut at five positions of `rbxRow`'s own
frame (`0x402c21`, `0x402c36`, `0x402c47`, `0x4033e9`, `0x4033f6`). There `rbx = 0x44e040`
(`Session.rbx_at`), and the anchor instruction does not assign `rbx` (`own_regs`).

`fd_4039a1`: the store writes `[0x451098, 0x4510a0)`, the child slot, clear of the descriptor
bytes; it is the one loose store of `BssFdSlotsStep` not in `slotLoosePCs` that `rbx` bounds. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.Session
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open Pid1Entries.Phase (ctxOf here_of anchor_step)

theorem err_holds {h s w} (inv : Invariant installed h s w) : errRow.Holds h s :=
  Row.holds_regs errRow err_closed (fun _ mem => by simp [errRow] at mem) rfl
    (fun _ mem => by simp [errRow] at mem) inv

/-- `rbx = 0x44e040` on `errRow`. -/
theorem rbx_err {h s w} (inv : Invariant installed h s w) {ctx} (here : Here s ctx)
    (on : ∃ p ∈ errRow.live, onSpan h ctx p) : ctx.get .rbx = 0x44e040 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ := err_holds inv ctx here on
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
    exact rbx_at _ (Nat.le_refl _) inv0 (ctxOf e0.before) (here_of sel0)
      ⟨p', pm, plo, phi, by rw [nil]; exact List.nil_prefix⟩
  · simp [errRow] at pmem

/-- The reap-error path's child-slot clear keeps the descriptor bytes. -/
theorem fd_4039a1 : FdStoreKeeps 0x4039a1 := by
  intro h s w i u es inv _ _ active at_ step a addr
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    rbx_err inv (here_of active) ⟨⟨0x40398d, 0x4039a1, []⟩, by simp [errRow, errLive],
      by show 0x40398d ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x4039a1; omega,
      List.nil_prefix⟩
  have reach : ReleasePC.reached (BitVec.ofNat 64 0x4039a1).toNat = true := by decide +kernel
  have ip : s.RIP = BitVec.ofNat 64 0x4039a1 := BitVec.eq_of_toNat_eq (by rw [at_]; rfl)
  obtain ⟨wk, row, spec⟩ := WriteCensus.All.writeSpec_of_reached (pc := BitVec.ofNat 64 0x4039a1) reach
  have only : WriteCensus.All.allEntries.all (fun r => r.1 != BitVec.ofNat 64 0x4039a1 ||
      r.2 == .regDisp 3 0x3058 8) = true := by decide +kernel
  have e := List.all_eq_true.mp only _ row
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at e
  subst e
  refine (spec inv active ip step).1 a ?_
  rintro ⟨j, hj, eq⟩
  have g : WriteCensus.gpr64 s 3 = 0x44e040 := rb
  rw [g] at eq
  have addrEq : ((0x44e040 : BitVec 64) + 0x3058 + BitVec.ofNat 64 j).toNat = 0x451098 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0x451098 + j % 2 ^ 64) % 2 ^ 64 = _
    omega
  rw [addrEq] at eq
  unfold BssFdAddress at addr
  omega

end ProvableZdr.Gate.Proof.Sub.Kept.Session
