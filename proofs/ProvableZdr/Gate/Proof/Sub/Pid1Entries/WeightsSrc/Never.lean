import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsStateSpans
import ProvableZdr.Gate.Proof.Sub.WeightsArm.StepCore
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore

/-! # The WEIGHTS handler's dead spans, from the engine's parts

`Never` hands its proof the engine's parts at the state and at every earlier source. Under the
WEIGHTS caller chain, `WInv` (from those parts, `winv_of_parts`) places every reached PC of the
handler in its prologue or its read-write region; the other PCs of `gate_phase` are dead. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept Pid1Entries.Weights

/-- The WEIGHTS handler's closure under its measured caller chain, from the engine's parts. -/
theorem weightsRegionP {h s w ctx pc} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx)
    (on : onSpan h ctx (.at pc chain))
    (reached : ReleasePC.reached pc = true) (fn : fnOf pc = 0x4011a0) :
    Sub.WeightsArm.PTag ctx ∨ pc ∈ Sub.WeightsArm.rwPCs := by
  have ip := (rip_of_on on).1
  have top := fnTop_of_parts inv parts past
  have rg := top.top ctx here (ip ▸ reached)
  rw [ip, fn] at rg
  obtain ⟨g, a, b, stack, cg, _, _⟩ := Sub.WeightsArm.stack_phase rg top.linked
  have caller := on.2.2
  simp only [callSites, stack, List.map_cons, List.map_nil, chain] at caller
  have ca : Sub.Pid1Stack.callPC a = 0x400dbe := by
    obtain ⟨tail, eq⟩ := caller
    exact (List.cons.inj (List.cons.inj eq).2).1.symm
  have region := (Sub.WeightsArm.winv_of_parts inv parts past).phase g a b stack cg ca ctx here
    (ip ▸ reached)
  rwa [ip] at region

theorem weightsNeverP {pc : Nat} (reached : ReleasePC.reached pc = true)
    (fn : fnOf pc = 0x4011a0) (outside : pc ∉ Sub.WeightsArm.proPCs ++ Sub.WeightsArm.rwPCs) :
    Never (.at pc chain) := by
  intro h s w inv parts past ctx here on
  rcases weightsRegionP inv parts past here on reached fn with tag | inside
  · exact outside (List.mem_append_left _ ((rip_of_on on).1 ▸ tag.mem))
  · exact outside (List.mem_append_right _ inside)

/-- A census of PCs outside the WEIGHTS handler's region, as dead spans. -/
theorem deadRowsP (pcs : List Nat) (ok : pcs.all (fun pc =>
    ReleasePC.reached pc && (fnOf pc == 0x4011a0) &&
    decide (pc ∉ Sub.WeightsArm.proPCs ++ Sub.WeightsArm.rwPCs)) = true) :
    ∀ p ∈ pcs.map (Span.at · chain), Never p := by
  intro p pm
  obtain ⟨pc, mem, rfl⟩ := List.mem_map.mp pm
  have row := List.all_eq_true.mp ok _ mem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at row
  intro h s w inv parts past ctx here
  exact weightsNeverP row.1.1 row.1.2 row.2 inv parts past ctx here

set_option maxRecDepth 100000 in
theorem readyTail_dead : ∀ p ∈ readyTail.dead, Never p :=
  deadRowsP _ (by decide +kernel)

set_option maxRecDepth 100000 in
theorem beforeReady_dead : ∀ p ∈ beforeReady.dead, Never p :=
  deadRowsP _ (by decide +kernel)

set_option maxRecDepth 100000 in
theorem resultRax_dead : ∀ p ∈ resultRax.dead, Never p :=
  deadRowsP _ (by decide +kernel)

end ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
