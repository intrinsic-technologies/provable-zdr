import ProvableZdr.Gate.Proof.Sub.Kept.SessionErrRbx
import ProvableZdr.Gate.Proof.Sub.Kept.FdStepCore

/-! # `rbx` on `gate_phase`'s reap-error path

The child-exit arm `0x4036a8 .. 0x40375b` jumps to `0x40398d` on a clock or overflow error.
It calls `kill` at `0x40399c`, clears the child slot with `mov QWORD PTR [rbx+0x3058],0x0` at
`0x4039a1`, and then calls `wait4` at `0x4039c2`. `Session.rbxRow` does not cover this path.
`errRow` does: it is the backward closure of `0x4039a1`, cut at five positions of `rbxRow`'s own
frame (`0x402c21`, `0x402c36`, `0x402c47`, `0x4033e9`, `0x4033f6`). There `rbx = 0x44e040`
(`Session.rbx_at`), and the anchor instruction does not assign `rbx` (`own_regs`).

`fd_4039a1`: the store writes `[0x451098, 0x4510a0)`, the child slot, clear of the descriptor
bytes; it is the one loose store of `BssFdSlotsStep` not in `slotLoosePCs` that `rbx` bounds. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.Session
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc (ctxOf here_of anchor_step)

/-- The reap-error path's child-slot clear keeps the descriptor bytes. -/
theorem fd_4039a1S : FdStoreKeepsS 0x4039a1 := by
  intro h s w i u es inv sf active at_ step a addr
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    rbx_err_src inv sf (here_of active) ⟨⟨0x40398d, 0x4039a1, []⟩, by simp [errRow, errLive],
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
