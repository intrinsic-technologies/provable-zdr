import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryReply
import ProvableZdr.Gate.Contracts.Receive.AttestSeedPointer
import ProvableZdr.Gate.Contracts.Receive.LoadSlot

/-! # The scalar validator receives this iteration's observed seed -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Receive Sub.Kept

/-- The seed in the buffer is the only draw since the loop head. -/
def SeedReady (h : List Edge) (s : KernelState) : Prop :=
  ∃ b, b.size = 32 ∧ HeadDraw h b ∧ bytesAt s 0x4479f0 b

theorem quiet_visible {h mid s w} (inv : Invariant installed (h ++ mid) s w)
    (noChild : outstandingChild h = none)
    (vis : ∀ x ∈ mid, ∃ ctx, Control.scrubContext x.before = some ctx) :
    (∀ x ∈ mid, AttestDrawEdge x) ∧ (rxAt installed mid).draws = [] := by
  apply quiet_suffix_no_saved inv noChild
  intro x mem task en f carries
  obtain ⟨ctx, live⟩ := vis x mem
  obtain ⟨t, found, ph⟩ := Sub.Kept.scrub_phase live
  rw [f] at found
  cases found
  rcases ph with user | parked <;> simp_all [Coverage.Carries]

theorem quiet_own_idle {h s w pre e tail v target} (inv : Invariant installed h s w)
    (split : h = pre ++ e :: tail) (prior : Invariant installed pre e.before v)
    (sel : Control.selected e.before) (off : ¬ ChildWindow e.before.RIP.toNat)
    (idle : ∀ x ∈ tail, idleAt x target) :
    (∀ x ∈ e :: tail, AttestDrawEdge x) ∧ (rxAt installed (e :: tail)).draws = [] := by
  apply quiet_visible (split ▸ inv) (selected_outside_no_child prior sel off)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact ⟨_, Control.activeContext sel.1 sel.2⟩
  · obtain ⟨ctx, on, _⟩ := (idle x later).2.1
    exact ⟨ctx, on⟩

private theorem SeedReady.advance {h mid s t w} (inv : Invariant installed (h ++ mid) t w)
    (seed : SeedReady h s) (quiet : (∀ x ∈ mid, AttestDrawEdge x) ∧ (rxAt installed mid).draws = [])
    (keep : ∀ j < 32, Control.gateByte t (0x4479f0+j) = Control.gateByte s (0x4479f0+j)) :
    SeedReady (h ++ mid) t := by
  obtain ⟨b, size, head, bytes⟩ := seed
  obtain ⟨_, found, _⟩ := inv.endpoint.pid1Process.task
  exact ⟨b, size, head.extend quiet.1 quiet.2,
    bytesAt_of_gateByte inv.endpoint.refined.machine found bytes (fun j lt => keep j (size ▸ lt))⟩

private def guardPath : InstructionPath :=
  ⟨fun j => ([0x401458,0x40145c,0x401462] : List (BitVec 64)).getD j 0,2⟩

/-- On the fallthrough, CMP saw 32 and both the comparison and the branch
preserved the observed seed. -/
theorem seed_at_guard (cov : GateTransferCoverage)
    (atCmp : ∀ {g t v}, Invariant installed g t v → Control.selected t → t.RIP = 0x401458 →
      t.regValue .rax = 32 → SeedReady g t)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401462) :
    SeedReady h s := by
  have inc : NoExceptionalIncoming guardPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cov
  obtain ⟨g, j, tail, _, _, eq, invJ, _, selJ, ipJ, runJ, idleJ, carryJ⟩ :=
    inc.last_step inv ⟨1, by decide⟩ ⟨_, Control.activeContext sel.1 sel.2, pc⟩ (by decide) (by decide)
  obtain ⟨fall, extJ, _⟩ := attest_draw_jne_frame invJ.endpoint.refined.machine selJ ipJ runJ
  have vJ := carryJ (by unfold KernelTables; rw [extJ])
  have dest : j.after.RIP = s.RIP := by rw [vJ.cpu]
  have zf := fall.mp (dest.trans pc)
  obtain ⟨f, c, mid, _, _, eqC, invC, _, selC, ipC, runC, idleC, carryC⟩ :=
    inc.last_step invJ ⟨0, by decide⟩ ⟨_, Control.activeContext selJ.1 selJ.2, ipJ⟩ (by decide) (by decide)
  obtain ⟨flag, extC, _⟩ := attest_draw_cmp_frame invC.endpoint.refined.machine selC ipC runC
  have vC := carryC (by unfold KernelTables; rw [extC])
  have flags : j.before.RFLAGS = c.after.RFLAGS := by rw [vC.cpu]
  rw [flags, flag] at zf
  have seedC := atCmp invC selC ipC (of_decide_eq_true zf)
  have seedJ : SeedReady g j.before := by
    have quiet := quiet_own_idle invJ eqC invC selC (by rw [ipC]; decide) idleC
    rw [eqC]
    apply SeedReady.advance (eqC ▸ invJ) seedC quiet
    intro n _
    exact (byte_view vC _).trans (by simp only [Control.gateByte, extC])
  have quiet := quiet_own_idle inv eq invJ selJ (by rw [ipJ]; decide) idleJ
  rw [eq]
  apply SeedReady.advance (eq ▸ inv) seedJ quiet
  intro n _
  exact (byte_view vJ _).trans (by simp only [Control.gateByte, extJ])

/-- Carry the seed along the existing 23-instruction scalar setup table. -/
theorem seed_at_scalar (cov : GateTransferCoverage)
    (atGuard : ∀ {g t v}, Invariant installed g t v → Control.selected t → t.RIP = 0x401462 → SeedReady g t)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401547) :
    SeedReady h s := by
  have pcs : ∀ j : Fin attestSetupPath.steps, ¬ChildWindow (attestSetupPath.pc j.val).toNat ∧
      attestSetupPath.pc (j.val+1) ≠ 0x400000 ∧ attestSetupPath.pc j.val ∈ attestSetupPCs := by decide +kernel
  have go (k : Nat) (bound : k ≤ attestSetupPath.steps) {g t v} (src : Invariant installed g t v)
      (on : Control.selected t) (ip : t.RIP = attestSetupPath.pc k) : SeedReady g t := by
    induction k generalizing g t v with
    | zero => exact atGuard src on ip
    | succ k ih =>
      let j : Fin attestSetupPath.steps := ⟨k, by omega⟩
      obtain ⟨f, e, rest, _, _, eq, srcE, _, onE, ipE, st, idle, carry⟩ :=
        NoExceptionalIncoming.last_step (p := attestSetupPath) (attest_setup_incoming cov) src j ⟨_, Control.activeContext on.1 on.2, ip⟩
          (pcs j).2.1 (pcs j).1
      have seed := ih (by omega) srcE onE ipE
      have frame := attest_setup_step_keeps_seed srcE.endpoint.refined.machine onE st (ipE ▸ (pcs j).2.2)
      have quiet := quiet_own_idle src eq srcE onE (ipE ▸ (pcs j).1) idle
      rw [eq]
      apply SeedReady.advance (eq ▸ src) seed quiet
      exact fun n lt => (byte_view (carry frame.1) _).trans (frame.2 n lt)
  exact go 23 (by decide) inv sel pc

end ProvableZdr.Gate.Proof.Pid1Crypto
