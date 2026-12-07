import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.ScalarBranches
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.ReturnOrigin
import ProvableZdr.Gate.Contracts.Receive.AttestMatchedDraw

/-! # The accepted scalar originates in the last completed draw -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser CallSetup Receive Sub.Kept Pid1Entries.Phase
open Sub.AttestIoctl.Key

private def publicArmRow : Row where
  anchors := [Span.at 0x4017f0]
  live := [⟨0x4017f8,0x401931,[]⟩]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem publicArm_closed : publicArmRow.closed = true := by kept_closed publicArmRow

/-- The decision at the scalar branch describes the actual draw since its head. -/
theorem scalar_draw_at_arm (handlers : Census.Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Pid1VisibleKept) (live : Coverage.Pid1LiveFramesOwn)
    (rets : Pid1RetAlignedOwn) (census : AttestSiteSteps MachineInv) (heads : DrawCompletionHead MachineInv)
    (image : ImageCertificate .p256) (auth : Crypto.AtCall Crypto.secretOp) (good : Bool)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = if good then 0x4017f0 else 0x4017dd) : Classified good h := by
  apply scalar_branch _ good inv sel pc
  intro g t v src on ip
  apply flag_after_scalar_check cov _ src on ip
  intro f u w' old su pu
  apply scalar_result_at_comparison cov _ image auth old su pu
  intro ls z vz iz sz pz
  apply seed_at_scalar cov _ iz sz pz
  intro xs a va ia sa pa
  apply seed_at_guard cov _ ia sa pa
  intro ys b vb ib sb pb ax
  exact draw_at_comparison handlers machine cov visible live rets census heads
    (attest_getrandom_from_origin attestReturnOrigin) ib sb pb ax

private theorem classified_at_and
    (positive : ∀ {g t v}, Invariant installed g t v → Control.selected t → t.RIP = 0x4017f0 → Classified true g)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401931) :
    Classified true h := by
  have held := Row.holds_regs publicArmRow publicArm_closed (by simp [publicArmRow]) rfl
    (by simp [publicArmRow]) inv
  have onS : ∃ p ∈ publicArmRow.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, by change 0x4017f8 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401931; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨g, e, v, rest, i, eq, src, dec, on, anch, _, _, stay, _⟩ := held _ (here_of sel) onS
  have ip := at_anchor (r := publicArmRow) rfl rfl anch
  have quiet := quiet_from_anchor inv eq src on dec
    (selected_outside_no_child src on (by rw [ip]; decide)) (by decide +kernel) stay
  exact eq ▸ (positive src on ip).extend quiet

theorem flag_anchor_cases {h e} (anch : Sub.Pid1Crypto.acceptFlagRow.Anchored h e) :
    e.before.RIP = 0x401931 ∨ e.before.RIP = 0x4017dd := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · simp only [Sub.Pid1Crypto.acceptFlagRow, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (pc_of_at rfl rfl lo hi)
    · exact .inr (pc_of_at rfl rfl lo hi)
  · cases mem

/-- The measured exit requires a nonzero R14B, excluding the XOR on the rejected
arm. The public-key arm and the suffix after the flag setter complete no draws. -/
theorem accept_origin (handlers : Census.Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Pid1VisibleKept) (live : Coverage.Pid1LiveFramesOwn)
    (rets : Pid1RetAlignedOwn) (census : AttestSiteSteps MachineInv) (heads : DrawCompletionHead MachineInv)
    (image : ImageCertificate .p256) (auth : Crypto.AtCall Crypto.secretOp) : AcceptOrigin := by
  intro h s w inv sel pc
  have nz := exit_r14 inv sel (by rw [pc]; decide) (by rw [pc]; decide)
  have onS : ∃ p ∈ Sub.Pid1Crypto.acceptFlagRow.live, onSpan h (ctxOf s) p :=
    ⟨Span.at 0x402d20, by decide, by change 0x402d20 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x402d20; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨g, e, v, rest, i, eq, src, dec, on, anch, regs, _, stay, _⟩ :=
    Sub.Pid1Crypto.acceptFlag_holds inv _ (here_of sel) onS
  rcases flag_anchor_cases anch with ip | ip
  · have old := classified_at_and (fun iv se addr =>
      scalar_draw_at_arm handlers machine cov visible live rets census heads image auth true iv se addr) src on ip
    have quiet := quiet_from_anchor inv eq src on dec
      (selected_outside_no_child src on (by rw [ip]; decide)) (by decide +kernel) stay
    have final : Classified true h := eq ▸ old.extend quiet
    obtain ⟨b, size, ⟨pre, mid, t, vt, split, oldInv, st, pt, draw, seen⟩, valid⟩ := final
    obtain ⟨scalar, decoded⟩ := Option.isSome_iff_exists.mp valid
    exact ⟨pre, mid, t, vt, b, scalar, split, oldInv, st, pt, draw, seen, size, decoded⟩
  · have zero := (xor4017dd.step src on (by rw [ip]; rfl) (anchor_step inv eq dec)).2
    have same : s.regValue .r14 = e.after.regValue .r14 := regs _ (by decide)
    exact (nz (by unfold r14b; rw [same, zero]; rfl)).elim

end ProvableZdr.Gate.Proof.Pid1Crypto
