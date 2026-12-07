import ProvableZdr.Gate.Proof.Sub.Pid1Table.StateTransport
import ProvableZdr.Gate.Proof.Sub.Kept.SpillCalls

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open Census Census.Prov CallSetup Sub.Kept Sub.Pid1FdSources Pid1Entries.State
open Sub.Pid1Stack.ClaimsJCopy KfSigkill KfSigkill.SessionRbxParts

private theorem stackBelowSpill : ReleasePC.cryptoCalls.all (fun row =>
    match Sub.Pid1Stack.rspRange row.1 with
    | some (_,hi) => decide (hi ≤ 0x447a98)
    | none => false) = true := by decide +kernel

theorem spill_kept_of_gate_steps (spill : SlotCalls.OutputSpill) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    {a : Nat} (lo : 0x447a98 ≤ a) (hi : a < 0x447aa0)
    (gateStep : ∀ i, d = .run i → Control.selected s → ReleasePC.reached s.RIP.toNat = true →
      Control.gateByte u a = Control.gateByte s a) :
    Control.gateByte u a = Control.gateByte s a := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,active⟩ := own
    rcases inv.endpoint.refined.machine.control active with gate | live
    · exact gateStep i rfl active (gate_reached_of_gateInstruction gate)
    · obtain ⟨g,e,tail,im,ret,cut,call,_,bytes,_⟩ := crypto_step inv live active step
      obtain ⟨_,prior⟩ := inv_at inv cut
      have old := src_at src cut
      have on := cryptoCall_selected call
      have below := List.all_eq_true.mp stackBelowSpill _ call.call
      dsimp only at below
      split at below
      · rename_i stkLo stkHi range
        have rsp := ((Pid1FdSources.parts_of_src old).frames.2.1.visible _ (Control.activeContext on.1 on.2)).1 stkLo stkHi range
        have rb : (e.before.regValue .rsp).toNat ≤ stkHi := rsp.2
        have hb : stkHi ≤ 0x447a98 := of_decide_eq_true below
        have stk := call.stack
        exact bytes a (by change 0x408000 ≤ a; omega) (by change a < 0x554728; omega) (by omega) (crypto_misses_state_or_spill prior old call (.inr ⟨lo,hi⟩))
      · cases below
  · have issue : CallsCarrier.IssueBounds SpillCalls.SpillWord := SpillCalls.spillIssue ⟨SlotCalls.ioctlRbx_src,spill⟩
    exact peer_step_bytes (Q := SpillCalls.SpillWord)
      (fun x hx => ⟨by change 0x408000 ≤ x; exact Nat.le_trans (by decide) hx.1,
        by change x < 0x554728; exact Nat.lt_trans hx.2 (by decide)⟩)
      inv (Pid1FdSources.parts_of_src src) step (fun i eq sel => own ⟨i,eq,sel⟩)
      (fun call => CallsCarrier.pendingCall_q issue inv src call)
      (fun _ _ _ found phase => CallsCarrier.blocked_q issue inv src found phase) a ⟨lo,hi⟩

end ProvableZdr.Gate.Proof.Sub.Pid1Table
