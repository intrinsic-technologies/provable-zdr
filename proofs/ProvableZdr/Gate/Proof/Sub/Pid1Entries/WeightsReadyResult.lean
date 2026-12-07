import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsControlFacts

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

/-- Both predecessors of the state-3 store. The live descriptor rules out the skip-close edge. -/
def finalClose : Row where
  anchors := [.at 0x400234 (0x4032ad :: chain), .at 0x4032ab chain]
  live := [⟨0x4032b2, 0x4032bb, chain⟩]

theorem finalClose_closed : finalClose.closed = true := by decide +kernel

theorem weighedSite {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    {ch : List Nat} (hasCaller : 0x400dbe ∈ ch) (pre : ch <+: callSites h)
    (away : s.RIP.toNat ≠ 0x400083) : siteAt h s = .weights :=
  siteOfCaller inv sel (pre.sublist.subset hasCaller) away

/-- The state-3 store inherits READY from the most recent close reply. -/
theorem readyAtStore (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4032bb) (caller : chain <+: callSites h) :
    ∃ k f, sealReady k = some f ∧ (monAt installed h).session.phase = .sending f (.ready k 0) := by
  have on : ∃ p ∈ finalClose.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨h0, e, _, tail, i, split, src, dec, active, anch, _, _, stay, _⟩ :=
    Row.holds_regs finalClose finalClose_closed (by simp [finalClose]) rfl (by simp [finalClose])
      inv _ (here_capture sel) on
  rcases anch with ⟨_, p, pm, pos⟩ | ⟨_, bad, _⟩
  · simp only [finalClose, List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl
    · have ip : e.before.RIP = 0x400234 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
      have site := weighedSite src active (by decide : 0x400dbe ∈ 0x4032ad :: chain) pos.2.2 (by rw [ip]; decide)
      obtain ⟨_, k, f, enc, send⟩ := (wrapperResults entry src site active).1 ip
      refine ⟨k, f, enc, ?_⟩
      rw [split]
      exact Sub.SealSite.quiet_stretch _ send (since_quiet (r := finalClose) (by decide +kernel) (split ▸ inv) dec stay)
    · have ip : e.before.RIP = 0x4032ab := BitVec.eq_of_toNat_eq (rip_of_on pos).1
      have site := weighedSite src active (by decide : 0x400dbe ∈ chain) pos.2.2 (by rw [ip]; decide)
      obtain ⟨run, taken⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P08.step4032ab
        src active ip dec (by decide +kernel) (by decide +kernel)
      obtain ⟨_, _, _, dest⟩ := Sub.MTruncate.jcc8_exec (p := 0x4032ab) (cc := 8) (d := 14)
        (T := 0x4032bb) (F := 0x4032ad) src.endpoint.refined.machine active ip (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) run
      rw [(guards entry src active site).descriptor ip, taken] at dest
      exact absurd dest (by decide)
  · simp [finalClose] at bad

/-- The READY fallthrough's exact outgoing frame and its session key. -/
theorem readyFallPhase (entry : Receive.WeightsEntry) (state : State.StateStep) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400e2a)
    (run : Engine.step P s (.run i) = .next u es) (fall : u.RIP = 0x400e30) :
    ∃ k f, sealReady k = some f ∧ (monAt installed h).session.phase = .sending f (.ready k 0) := by
  obtain ⟨_, _, _, _, tail, split, src, _, active, store, caller, quiet⟩ := readyStoreOrigin state inv sel pc run fall
  obtain ⟨k, f, enc, send⟩ := readyAtStore entry src active store caller
  exact ⟨k, f, enc, split ▸ Sub.SealSite.quiet_stretch _ send quiet⟩

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
