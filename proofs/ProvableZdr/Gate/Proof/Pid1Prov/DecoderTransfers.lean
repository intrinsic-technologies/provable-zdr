import ProvableZdr.Gate.Proof.Pid1Prov.DecoderPreserved
import ProvableZdr.Gate.Proof.Pid1Prov.DecoderTextWord

/-! The transfers from the three outer decoders into phase-local pointer-store
rows, together with the cursor updates inside Dec::head and Dec::take. -/
namespace ProvableZdr.Gate.Proof.Pid1Prov.Decoder
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept

private theorem pairChecks (p : SavedPointer) : ∀ edge ∈ p.pairs,
    covers p.afterPop.live edge.1 [] = true ∧ regsOK p.afterPop edge.1 = true ∧
    literalDispPointer edge.2 p.reg p.value FixedObject.phaseLocals.objectBound Control.phaseSP = true := by
  cases p <;> decide +kernel

private theorem restoredStep (p : SavedPointer) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (reached : ReleasePC.reached u.RIP.toNat = true)
    (member : (s.RIP.toNat, u.RIP.toNat) ∈ p.pairs) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨live, keeps, target⟩ := pairChecks p _ member
  have before := p.restoredAt p.wordKept inv src on live
  have still := own_regs keeps inv on rfl step p.reg (List.mem_singleton_self _)
  exact literalDispLanding target reached (still.trans before) ⟨_, rfl, rfl⟩ (by decide)

theorem phasePointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (reached : ReleasePC.reached u.RIP.toNat = true)
    (selected : phasePointerEdge s.RIP.toNat u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  unfold phasePointerEdge at selected
  rw [Bool.or_eq_true] at selected
  rcases selected with cursor | outer
  · exact cursorPointerStep inv src on step reached cursor
  · obtain ⟨p,_,member⟩ := List.any_eq_true.mp outer
    exact restoredStep p inv src on step reached (List.contains_iff_mem.mp member)

end ProvableZdr.Gate.Proof.Pid1Prov.Decoder
