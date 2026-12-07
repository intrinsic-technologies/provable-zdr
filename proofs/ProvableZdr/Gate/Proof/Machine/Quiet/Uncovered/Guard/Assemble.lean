import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PointerStores
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PointerLoadsA
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PointerLoadsB
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.IndirectDispatch
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.RepStos

/-! # The successor obligations of an ordinary run, assembled from the residue modules -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem forall_append {P : Nat → Prop} {a b : List Nat} (ha : ∀ x ∈ a, P x)
    (hb : ∀ x ∈ b, P x) :
    ∀ x ∈ a ++ b, P x := fun x m => (List.mem_append.mp m).elim (ha x) (hb x)

theorem storeResidue_guard : ∀ pc ∈ storeResidue, ResidueGuard pc :=
  forall_append (forall_append (forall_append (forall_append (forall_append (forall_append
    (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append
    (storeResidue_400400_guard) storeResidue_4005f0_guard) storeResidue_400980_guard)
    storeResidue_4011a0_guard) storeResidue_405e70_guard) storeResidue_406010_guard)
    storeResidue_406060_guard) storeResidue_4062b0_guard) storeResidue_406310_guard)
    storeResidue_4063b0_guard) storeResidue_406410_guard) storeResidue_406520_guard)
    storeResidue_4065d0_guard

theorem loadResidue_guard : ∀ pc ∈ loadResidue, ResidueGuard pc :=
  forall_append (forall_append (forall_append (forall_append (forall_append (forall_append
    (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append
    (loadResidue_400400_guard) loadResidue_4005f0_guard) loadResidue_4011a0_guard)
    loadResidue_405e70_guard) loadResidue_406010_guard) loadResidue_406060_guard)
    loadResidue_406310_guard) loadResidue_4063b0_guard) loadResidue_406410_guard)
    loadResidue_406520_guard) loadResidue_4065d0_guard) loadResidue_406720_guard)
    loadResidue_406820_guard

theorem indirectResidue_guard : ∀ pc ∈ indirectResidue, ResidueGuard pc :=
  forall_append (forall_append (forall_append (forall_append (indirectResidue_400980_guard)
    indirectResidue_4011a0_guard) indirectResidue_405e70_guard) indirectResidue_4063b0_guard)
    indirectResidue_406520_guard

theorem repResidue_guard : ∀ pc ∈ repResidue, ResidueGuard pc :=
  forall_append (forall_append (forall_append (forall_append (repResidue_400014_guard)
    repResidue_400047_guard) repResidue_400083_guard) repResidue_4066d0_guard)
    repResidue_4067f0_guard

theorem residue_guard : ∀ pc ∈ residue, ResidueGuard pc :=
  forall_append (forall_append (forall_append storeResidue_guard loadResidue_guard)
    indirectResidue_guard) repResidue_guard

/-- Everything `ordinary_run_machine` needs at the successor of an ordinary run. -/
theorem run_after {h s w i u} (r : RunAfter h s w i u) :
    OperandGuards u ∧
      (u.RIP.toNat ∈ ReleasePC.stos → ∃ start count byte,
        Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u (Machine.ThreadContext.capture u)
          start count byte) ∧
      (dispatcherCut u.RIP.toNat → Control.DispatcherFrame u) := by
  refine ⟨?_, stos_progress_after r, dispatcher_frame_after r⟩
  by_cases m : u.RIP.toNat ∈ residue
  · exact residue_guard _ m r rfl
  · exact r.mechanical m

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
