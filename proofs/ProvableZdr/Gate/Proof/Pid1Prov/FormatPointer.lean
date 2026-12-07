import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites
import ProvableZdr.Gate.Proof.Pid1Prov.PhaseIndexPointer

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census Census.Prov Sub.Kept

/-- Both format loops keep the stack base and the bounded index across the
instruction immediately preceding each byte store. -/
theorem formatPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (pair : (s.RIP.toNat, u.RIP.toNat) ∈ formatIndexPairs) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have checks : ∀ q ∈ formatIndexPairs, (0x4011b1 ≤ q.1 ∧ q.1 ≤ 0x4057e4) ∧
      regsOK {anchors := [], live := [], regs := [.rsp]} q.1 = true ∧
      regsOK {anchors := [], live := [], regs := [formatIndexReg q.2]} q.1 = true ∧
      phaseIndexPointer q.2 (formatIndexReg q.2) 0x3fe = true := by decide +kernel
  obtain ⟨range, sp, index, target⟩ := checks _ pair
  have bound := formatIndex_of_prep (prepInv_of_source inv src) on pair rfl
  apply phaseIndexLanding target reached (phaseRspStep inv on range sp step)
  exact (own_regs index inv on rfl step _ (List.mem_singleton_self _)) ▸ bound

end ProvableZdr.Gate.Proof.Pid1Prov
