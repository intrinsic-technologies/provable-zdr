import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsStateSpans
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsReadyPath
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsWire

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

/-- Turn a census of PCs outside the WEIGHTS handler into the row's dead spans. -/
theorem deadRows (pcs : List Nat) (ok : pcs.all (fun pc =>
    ReleasePC.reached pc && (fnOf pc == 0x4011a0) &&
    decide (pc ∉ Sub.WeightsArm.proPCs ++ Sub.WeightsArm.rwPCs)) = true) :
    ∀ p ∈ pcs.map (Span.at · chain), Never p := by
  intro p pm
  obtain ⟨pc, mem, rfl⟩ := List.mem_map.mp pm
  have row := List.all_eq_true.mp ok _ mem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at row
  intro h s w inv parts past ctx here
  exact weightsNever row.1.1 row.1.2 row.2 inv parts past ctx here

private theorem beforeReady_dead : ∀ p ∈ beforeReady.dead, Never p :=
  deadRows _ (by decide +kernel)

private theorem readyTail_dead : ∀ p ∈ readyTail.dead, Never p :=
  deadRows _ (by decide +kernel)

/-- Every position on the WEIGHTS row ending before the final store still has state 2. -/
theorem beforeReady_two (step : State.StateStep) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (on : ∃ p ∈ beforeReady.live, onSpan h (ThreadContext.capture s) p) :
    Control.gateByte s State.stateAddr = some 2 := by
  have holds := Row.holds_regs beforeReady beforeReady_closed (by simp [beforeReady]) rfl beforeReady_dead inv
  obtain ⟨h0, e, _, tail, i, split, src, dec, active, anch, byte⟩ :=
    State.since_byte (r := beforeReady) (by decide +kernel) step parts_of_inv inv
      (holds _ (here_capture sel) on)
  rcases anch with ⟨_, p, pm, pos⟩ | ⟨_, bad, _⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x400da8 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    obtain ⟨_, _, _, _, _, _, _, _, _, state⟩ := (walkGoal idleFrame readEdge_holds).2.1 src active ip
    have run := (after_edge (split ▸ inv.reached)).1
    rw [dec] at run
    exact byte.trans ((step src (parts_of_inv src) (past_of_inv src) run (fun _ _ _ => by rw [ip]; decide)).trans state)
  · simp [beforeReady] at bad

/-- The READY fallthrough has a unique source on the WEIGHTS tail. It is the state-3 store,
and the suffix from this store has no PID-1 call. -/
theorem readyStoreOrigin (step : State.StateStep) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x400e2a) (run : Engine.step P s (.run i) = .next u es)
    (fall : u.RIP = 0x400e30) :
    ∃ h0, ∃ e : Edge, ∃ w0 j tail, h = h0 ++ e :: tail ∧ Invariant installed h0 e.before w0 ∧
      e.decision = .run j ∧ Control.selected e.before ∧ e.before.RIP = 0x4032bb ∧
      chain <+: callSites h0 ∧ (∀ y ∈ e :: tail, Sub.SealSite.QuietEdge y) := by
  have three := State.jneFall_state step parts_of_inv (fun inv => Invariant.prefixMachineInv inv)
    (fun inv => Pid1Phase.prior_transfers inv) inv sel pc run fall
  have on : ∃ p ∈ readyTail.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400dc3, 0x400e2a, []⟩, by simp [readyTail],
      by change _ ≤ s.RIP.toNat; rw [pc]; decide, by change s.RIP.toNat ≤ _; rw [pc]; decide,
      List.nil_prefix⟩
  obtain ⟨h0, e, w0, tail, j, split, src, dec, active, anch, _, _, stay, last⟩ :=
    Row.holds_regs readyTail readyTail_closed (by simp [readyTail]) rfl readyTail_dead inv _ (here_capture sel) on
  have run0 := (after_edge (split ▸ inv.reached)).1
  rw [dec] at run0
  have byte := State.byte_suffix readyTail (by decide +kernel) step parts_of_inv h0 e tail (split ▸ inv) stay last
  have three0 := byte.symm.trans three
  rcases anch with ⟨_, p, pm, pos⟩ | ⟨_, bad, _⟩
  · simp only [readyTail, List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl | rfl
    · exact ⟨h0, e, w0, j, tail, split, src, dec, active, BitVec.eq_of_toNat_eq (rip_of_on pos).1,
        pos.2.2, since_quiet (r := readyTail) (by decide +kernel) (split ▸ inv) dec stay⟩
    all_goals
      have source := (rip_of_on pos).1
      have on0 : ∃ p ∈ beforeReady.live, onSpan h0 (ThreadContext.capture e.before) p := by
        first
        | exact ⟨.at 0x4057dd chain, by simp [beforeReady], pos⟩
        | exact ⟨⟨0x403111, 0x4032b5, chain⟩, by simp [beforeReady],
            by rw [source]; decide, by rw [source]; decide, pos.2.2⟩
      have two := beforeReady_two step src active on0
      have preserved := step src (parts_of_inv src) (past_of_inv src) run0
        (fun _ _ _ => by change (ThreadContext.capture e.before).RIP.toNat ∉ State.writerPCs; rw [source]; decide)
      rw [preserved, two] at three0
      contradiction
  · simp [readyTail] at bad

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
