import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.ScalarFlags

/-! # The two arms of the scalar check -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup Receive Sub.Kept Pid1Entries.Phase

/-- The head-to-current interval contains a single draw with this decoder result. -/
def Classified (good : Bool) (h : List Edge) : Prop :=
  ∃ b, b.size = 32 ∧ HeadDraw h b ∧ (Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b).isSome = good

theorem Classified.extend {good h later} (src : Classified good h)
    (quiet : (∀ e ∈ later, AttestDrawEdge e) ∧ (rxAt installed later).draws = []) :
    Classified good (h ++ later) := by
  obtain ⟨b, size, head, dec⟩ := src
  exact ⟨b, size, head.extend quiet.1 quiet.2, dec⟩

private def alRow : Row where
  anchors := [Span.at 0x40155f]
  live := [⟨0x401561, 0x4017db, []⟩]
  regs := [.rax]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem al_closed : alRow.closed = true := by kept_closed alRow

private theorem flag_at_test (flags : ∀ {g t v}, Invariant installed g t v → Control.selected t →
      t.RIP = 0x40155f → ScalarFlag g t)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4017db) :
    ScalarFlag h s := by
  have held := Row.holds_regs alRow al_closed (by simp [alRow]) rfl (by simp [alRow]) inv
  have n : s.RIP.toNat = 0x4017db := by rw [pc]; rfl
  have onS : ∃ p ∈ alRow.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, by change 0x401561 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x4017db; omega, List.nil_prefix⟩
  obtain ⟨pre, e, v, rest, i, eq, src, dec, on, anchor, regs, _, stay, _⟩ := held _ (here_of sel) onS
  have ip := Sub.AttestIoctl.Key.at_anchor (r := alRow) rfl rfl anchor
  obtain ⟨b, size, head, good⟩ := flags src on ip
  have quiet := quiet_from_anchor inv eq src on dec
    (selected_outside_no_child src on (by rw [ip]; decide)) (by decide +kernel) stay
  have keep := own_regs (r := alRow) (pc := 0x40155f) (by decide +kernel)
    src on (by rw [ip]; rfl) (anchor_step inv eq dec) .rax (by decide)
  have ax : s.regValue .rax = e.before.regValue .rax := (regs _ (by decide)).trans keep
  refine ⟨b, size, eq ▸ head.extend quiet.1 quiet.2, ?_⟩
  change ((s.regValue .rax).setWidth 8 == 0) = _
  rw [ax]
  exact good

private theorem testAL : SlotLoops.OwnStep 0x4017d9 fun s u =>
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rax).setWidth 8 == 0) ∧
      u.regValue .rax = s.regValue .rax := by
  refine ⟨fun {g t v i u es} inv sel ip st => ?_⟩
  have pc : _ = (0x4017d9 : BitVec 64) := BitVec.toNat_inj.mp ip
  have eff := (Census.F4011a0P01.row4017d9.step inv.endpoint.refined.machine sel pc st).1
  have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((t.regValue .rax).setWidth 8 &&& (t.regValue .rax).setWidth 8) == 0) :=
    eff.flags.2.2.2.1
  exact ⟨selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff), by simpa using flag,
    eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl⟩

private def arm (good : Bool) : BitVec 64 := if good then 0x4017f0 else 0x4017dd
private def branchRow (good : Bool) : Row where
  anchors := [Span.at 0x4017db]
  live := [Span.at (arm good).toNat]

private theorem branch_closed (good : Bool) : (branchRow good).closed = true := by
  cases good <;> kept_closed branchRow

theorem scalar_branch
    (flags : ∀ {g t v}, Invariant installed g t v → Control.selected t → t.RIP = 0x40155f → ScalarFlag g t)
    (good : Bool) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = arm good) :
    Classified good h := by
  let r := branchRow good
  have held := Row.holds_regs r (branch_closed good) (by simp [r,branchRow]) rfl (by simp [r,branchRow]) inv
  have onS : ∃ p ∈ r.live, onSpan h (ctxOf s) p :=
    ⟨_, List.mem_singleton_self _, by change (arm good).toNat ≤ s.RIP.toNat; rw [pc]; exact Nat.le_refl _,
      by change s.RIP.toNat ≤ (arm good).toNat; rw [pc]; exact Nat.le_refl _, List.nil_prefix⟩
  obtain ⟨g, j, v, rest, i, eq, src, dec, on, anch, _, _, stay, _⟩ := held _ (here_of sel) onS
  have ip := Sub.AttestIoctl.Key.at_anchor (r := r) rfl rfl anch
  have st := anchor_step inv eq dec
  obtain ⟨b, size, head, value⟩ := flag_at_test flags src on ip
  obtain ⟨_, prev, _, _, _, _, _, _, ⟨zf, ax⟩, cap⟩ :=
    SlotLoops.prev_step src on (cur := 0x4017db) (by rw [ip]; rfl) (by decide +kernel) testAL
  have flag : (StatusFlags.ofRFLAGS j.before.RFLAGS).ZF =
      (Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b).isSome := by
    change ((j.before.regValue .rax).setWidth 8 == 0) = _ at value
    rw [SlotLoops.reg_of_cap cap, ax] at value
    rw [SlotLoops.flags_of_cap cap, zf, value]
  obtain ⟨_,ext,_,rip⟩ := jumpForm_step_exact (.jcc8 4 0x13) src.endpoint.refined.machine on
    (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) st
  have match_ : (Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b).isSome = good := by
    change j.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS j.before.RFLAGS) then _ else _) at rip
    rw [ip] at rip
    have cond : condHolds 4 (StatusFlags.ofRFLAGS j.before.RFLAGS) =
        (Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b).isSome := flag
    rw [cond] at rip
    cases good <;> cases d : (Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b).isSome <;> first | rfl | skip
    all_goals
      rw [d] at rip
      have bad := congrArg BitVec.toNat rip
      first | change j.after.RIP.toNat = 0x4017f0 at bad | change j.after.RIP.toNat = 0x4017dd at bad
      obtain ⟨p, mem, lo, hi⟩ := Sub.AttestIoctl.Key.after_on inv onS eq stay
        (Sub.AttestIoctl.Key.selected_ext ext on) (by rw [bad]; decide +kernel)
      simp only [r, branchRow, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> (simp [arm] at lo hi; omega)
  have quiet := quiet_from_anchor inv eq src on dec
    (selected_outside_no_child src on (by rw [ip]; decide)) (by cases good <;> decide +kernel) stay
  exact ⟨b, size, eq ▸ head.extend quiet.1 quiet.2, match_⟩

end ProvableZdr.Gate.Proof.Pid1Crypto
