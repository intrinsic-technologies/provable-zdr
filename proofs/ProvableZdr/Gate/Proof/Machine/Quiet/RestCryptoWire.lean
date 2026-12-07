import ProvableZdr.Gate.Proof.Machine.Quiet.RestForkWire
import ProvableZdr.Gate.Proof.Sub.Kept.CryptoStoreBounds

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept

private theorem scalar_above_stack : ReleasePC.cryptoCalls.all (fun row =>
    match Sub.Pid1Stack.rspRange row.1 with
    | some (_, hi) => decide (hi ≤ 0x451040)
    | none => false) = true := by decide +kernel

private theorem scalar_memory {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (live : Control.LiveCrypto h s) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    memory u pid1 0x451040 32 = memory s pid1 0x451040 32 := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  have ordinary := (Census.LiveCryptoDF.liveCrypto_step_core inv live sel step).1
  obtain ⟨pre, e, _, _, _, split, call, cert, _, _, _, _, _, atState⟩ := live
  obtain ⟨_, prior⟩ := inv.prefix pre.length e (by simp [split])
  rw [split, List.take_left] at prior
  have facts := src_prefix src split
  have selected := cryptoCall_selected call
  have below := List.all_eq_true.mp scalar_above_stack _ call.call
  dsimp only at below
  split at below
  · rename_i lo hi range
    have bound := ((parts_of_src facts).frames.2.1.visible _
      (Control.activeContext selected.1 selected.2)).1 lo hi range
    have upper : (e.before.regValue .rsp).toNat ≤ hi := bound.2
    have stack := call.stack
    have limit : hi ≤ 0x451040 := of_decide_eq_true below
    have frame := cert.entryFrame atState ordinary
    obtain ⟨ref, _, _⟩ := ordinary
    apply frame.memory ref _ _ (by decide)
    intro j lt
    exact outside_footprint (by omega) (crypto_output_apart_scalar prior
      (callOutputRegs_of_src prior facts) call (by omega) (by omega)) (by omega) (by omega)
  · cases below

/-- The crypto text and its measured returns avoid the wire rows. The call's
output and stack footprint leave the retained attestation scalar readable. -/
theorem wire_crypto {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (live : Control.LiveCrypto h s) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨_, _, tables, _, _, next⟩ := Census.LiveCryptoDF.liveCrypto_step_core inv live sel step
  have selected : Control.selected u := by
    unfold Control.selected
    rw [tables]
    exact sel
  apply wire_selected_away inv hist quiet selected _ (scalar_memory inv src live sel step)
  rcases next with ⟨_, outside⟩ | ⟨_, e, _, _, ret, _, call, _, _, _, pc, _, _, _, hi⟩
  · exact outsideWire_of_outside outside
  · have address : u.RIP.toNat = ret := by
      rw [pc]
      change ret % (2 ^ 64) = ret
      exact Nat.mod_eq_of_lt (by omega)
    rw [address]
    exact (show ∀ r ∈ ReleasePC.cryptoCalls, outsideWire r.2.2 = true by decide +kernel) _ call.call

end ProvableZdr.Gate.Proof.QuietRest
