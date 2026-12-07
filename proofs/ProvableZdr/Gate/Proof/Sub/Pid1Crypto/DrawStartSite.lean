import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryQuiet
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.Caller
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Reload
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # The monitor at the initial draw setup

The tag-1 arrival occurs at the ATTEST arm in gate_main. Two syscall-free rows
connect that arm to the initial NOP in gate_phase. The first row uses the two
CALL sites that dispatched opcode 1. The second covers the register setup. -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept Pid1Entries.Phase

def armSetupRow : Row where
  anchors := [Span.at 0x400d32]
  live := [⟨0x400d39, 0x400d48, []⟩, ⟨0x400014, 0x400020, [0x400d48]⟩,
    ⟨0x4011a0, 0x4011c0, [0x400020, 0x400d48]⟩, ⟨0x4013fd, 0x401400, [0x400020, 0x400d48]⟩]

def firstSetupRow : Row where
  anchors := [Span.at 0x401400]
  live := [⟨0x401408, 0x401447, []⟩]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem armSetup_closed : armSetupRow.closed = true := by kept_closed armSetupRow
theorem firstSetup_closed : firstSetupRow.closed = true := by kept_closed firstSetupRow

/-- The monitor phase and the matching transcript challenge at a selected PC. -/
def DrawingAt (pc : BitVec 64) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = pc →
    ∃ nonce, (monAt installed h).session.phase = .drawing nonce 0 ∧ challenge (rxAt installed h) = some nonce

private theorem drawing_to_live {r : Row} {a : Nat} (anch : r.anchors = [Span.at a])
    (ret : r.returns = []) (small : a < 2^64)
    (noSys : (r.live ++ r.anchors).all Sub.Kept.PhaseSrc.noSys = true)
    (atAnchor : DrawingAt (BitVec.ofNat 64 a)) {h s w} (inv : Invariant installed h s w)
    (holds : r.Holds h s) (sel : Control.selected s) (on : ∃ p ∈ r.live, onSpan h (ctxOf s) p) :
    ∃ nonce, (monAt installed h).session.phase = .drawing nonce 0 ∧ challenge (rxAt installed h) = some nonce := by
  obtain ⟨h0, e, v, rest, i, eq, src, dec, se, found, _, _, stay, _⟩ := holds _ (here_of sel) on
  have ip := Sub.AttestIoctl.Key.at_anchor anch ret found small
  obtain ⟨nonce, phase, ch⟩ := atAnchor src se ip
  have noChild : outstandingChild h0 = none := by
    rw [Launch.outstandingChild_eq_active installed h0 src.endpoint.monitor]
    have pre : Launch.IsPreRequestPhase (monAt installed h0).session.phase := by rw [phase]; trivial
    have clean := (Launch.monAt_monInv installed h0 src.endpoint.monitor).preNone pre
    simp [Launch.activeChild, clean]
  obtain ⟨edges, empty⟩ := quiet_from_anchor inv eq src se dec noChild noSys stay
  rw [eq]
  refine ⟨nonce, ?_, challenge_of_frames_prefix (frames_prefix _ _) ch⟩
  rw [Receive.attest_draw_interval edges, empty]
  exact phase

/-- Transport the tag-1 arrival from gate_main through both dispatch calls and
the setup instructions, up to the initial NOP at 0x401447. -/
theorem drawing_at_setup (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (arm : DrawingAt 0x400d32) : DrawingAt 0x401447 := by
  have moved : DrawingAt 0x401400 := by
    intro h s w inv sel pc
    have chain := Sub.AttestIoctl.Nonce.attest_arm_chain coverage machine inv sel pc
    have held := Row.holds_regs armSetupRow armSetup_closed (by simp [armSetupRow]) rfl (by simp [armSetupRow]) inv
    apply drawing_to_live (r := armSetupRow) rfl rfl (by decide) (by decide +kernel) arm inv held sel
    exact ⟨⟨0x4013fd, 0x401400, [0x400020, 0x400d48]⟩, by decide,
      by change 0x4013fd ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x401400; rw [pc]; decide, chain⟩
  intro h s w inv sel pc
  have held := Row.holds_regs firstSetupRow firstSetup_closed (by simp [firstSetupRow]) rfl (by simp [firstSetupRow]) inv
  apply drawing_to_live (r := firstSetupRow) rfl rfl (by decide) (by decide +kernel) moved inv held sel
  exact ⟨⟨0x401408, 0x401447, []⟩, by decide,
    by change 0x401408 ≤ s.RIP.toNat; rw [pc]; decide,
    by change s.RIP.toNat ≤ 0x401447; rw [pc]; decide, List.nil_prefix⟩

end ProvableZdr.Gate.Proof.Pid1Crypto
