import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkGate
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkCalls
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadBoot
import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Kept

private theorem terminal_zero {h s w i u es a} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4000a7) (step : Engine.step P s (.run i) = .next u es)
    (old : Control.gateByte s a = some 0) : Control.gateByte u a = some 0 := by
  by_cases may : (WriteCensus.WriteKind.rep 1).MayWrite s a
  · obtain ⟨n, v, _, dst, run, _, _, _, _, _, _, _, filled⟩ :=
      Cleanup.terminal_scrub_iteration inv sel pc i
    obtain ⟨rfl, -⟩ := Step.Result.next.inj (run.symm.trans step)
    obtain ⟨_, j, hj, ha⟩ := may
    obtain rfl : j = 0 := by omega
    have r : (s.regValue .rdi).toNat = a := by simpa using ha.symm
    rw [show rdi.read s = s.regValue .rdi from rfl, r] at dst
    have b := filled n (by omega)
    rw [← dst] at b
    exact Contracts.Wire.gateByte_of_bytesAt b ⟨0, Nat.one_pos⟩
  · rw [(WriteCensus.SpecialRows.w4000a7 inv sel pc step).1 a may]; exact old

/-- Only the selected WEIGHTS increment can turn a zero index byte into a nonzero one. -/
theorem zero_step {h s w d u es a} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es)
    (except : ∀ i, d = .run i → Control.selected s → s.RIP ≠ 0x403216) (addr : IndexByte a)
    (old : Control.gateByte s a = some 0) : Control.gateByte u a = some 0 := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,on⟩ := own
    by_cases scrub : s.RIP = 0x4000a7
    · exact terminal_zero inv on scrub step old
    rw [← old]
    rcases inv.endpoint.refined.machine.control on with gate | liveC
    · exact gate_keeps inv src on gate step scrub (except i rfl on) a addr
    obtain ⟨pre,e,tail,im,ret,split,call,_,bytes,_⟩ := crypto_step inv liveC on step
    obtain ⟨_,prior⟩ := inv.prefix pre.length e (by simp [split])
    rw [split,List.take_left] at prior
    have oldSrc := src_prefix src split
    have below := List.all_eq_true.mp crypto_rsp_below _ call.call
    dsimp only at below
    split at below
    · rename_i lo hi range
      have sel := cryptoCall_selected call
      have rsp := ((parts_of_src oldSrc).frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1 lo hi range
      have cap : hi ≤ 0x44e001 := of_decide_eq_true below
      have upper : (e.before.regValue .rsp).toNat ≤ hi := rsp.2
      have stk := call.stack
      obtain ⟨loA,hiA⟩ := addr
      exact bytes _ (by omega) (by omega) (by omega) (crypto_apart prior oldSrc call ⟨loA,hiA⟩)
    · cases below
  · rw [← old]
    exact peer_step_bytes (Q := IndexByte) (fun _ q => by unfold IndexByte at q; omega) inv
      (parts_of_src src) step (fun i d sel => own ⟨i,d,sel⟩)
      (fun c => CallsCarrier.pendingCall_q issue inv src c)
      (fun _ _ _ got ph => CallsCarrier.blocked_q issue inv src got ph) _ addr

/-- Read the initial word through any prefix that has not run the WEIGHTS increment. -/
theorem zero_before_increment_of_past {h s w} (inv : Invariant installed h s w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → SourceFacts pre x.before)
    (noInc : ∀ e ∈ h, ∀ i, e.decision = .run i → Control.selected e.before → e.before.RIP ≠ 0x403216)
    {a : Nat} (addr : IndexByte a) : Control.gateByte s a = some 0 := by
  have fold {h s} (reached : Reached installed h s) : ∀ {w}, Invariant installed h s w →
      (∀ {pre x tail}, h = pre ++ x :: tail → SourceFacts pre x.before) →
      (∀ e ∈ h, ∀ i, e.decision = .run i → Control.selected e.before → e.before.RIP ≠ 0x403216) →
      Control.gateByte s a = some 0 := by
    induction reached with
    | boot ok loaded =>
      intro w _ _ _
      exact loaded_scalar_page loaded (by unfold IndexByte at addr; omega) (by unfold IndexByte at addr; omega)
    | @snoc h s d u es past step ih =>
      intro w now sf clear
      let e := Edge.mk s d u es
      obtain ⟨_,prior⟩ := now.prefix h.length e (by simp [e])
      rw [List.take_left] at prior
      have oldSrc : SourceFacts h s := sf (tail := []) (show h ++ [e] = h ++ e :: [] from rfl)
      exact zero_step prior oldSrc step (clear e (by simp [e])) addr
        (ih prior (fun eq => src_prefix oldSrc eq) (fun x m => clear x (List.mem_append_left _ m)))
  exact fold inv.reached inv past noInc

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
