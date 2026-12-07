import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsResultSpans
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RecordArms
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp
import ProvableZdr.Gate.Proof.Sub.WeightsArm.Step
import ProvableZdr.Gate.Census.Rows.F4011a0P06

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

/-- Read the WEIGHTS handler's closure under its measured caller chain. -/
theorem weightsRegion {h s w ctx pc} (inv : Invariant installed h s w) (here : Here s ctx)
    (on : onSpan h ctx (.at pc chain))
    (reached : ReleasePC.reached pc = true) (fn : fnOf pc = 0x4011a0) :
    Sub.WeightsArm.PTag ctx ∨ pc ∈ Sub.WeightsArm.rwPCs := by
  have ip := (rip_of_on on).1
  have top := fnTop_of_parts inv (parts_of_inv inv) (past_of_inv inv)
  have rg := top.top ctx here (ip ▸ reached)
  rw [ip, fn] at rg
  obtain ⟨g, a, b, stack, cg, _, _⟩ := Sub.WeightsArm.stack_phase rg top.linked
  have caller := on.2.2
  simp only [callSites, stack, List.map_cons, List.map_nil, chain] at caller
  have ca : Sub.Pid1Stack.callPC a = 0x400dbe := by
    obtain ⟨tail, eq⟩ := caller
    exact (List.cons.inj (List.cons.inj eq).2).1.symm
  have region := (Sub.WeightsArm.winv_of_inv inv).phase g a b stack cg ca ctx here (ip ▸ reached)
  rwa [ip] at region

theorem weightsNever {pc : Nat} (reached : ReleasePC.reached pc = true)
    (fn : fnOf pc = 0x4011a0) (outside : pc ∉ Sub.WeightsArm.proPCs ++ Sub.WeightsArm.rwPCs) :
    Never (.at pc chain) := by
  intro h s w inv _ _ ctx here on
  rcases weightsRegion inv here on reached fn with tag | inside
  · exact outside (List.mem_append_left _ ((rip_of_on on).1 ▸ tag.mem))
  · exact outside (List.mem_append_right _ inside)

theorem resultRax_never : ∀ p ∈ resultRax.dead, Never p := by
  intro p pm
  obtain ⟨pc, mem, rfl⟩ := List.mem_map.mp pm
  have check : [0x4030db, 0x4030e6, 0x40310c].all (fun pc =>
    ReleasePC.reached pc && (fnOf pc == 0x4011a0) &&
      decide (pc ∉ Sub.WeightsArm.proPCs ++ Sub.WeightsArm.rwPCs)) = true := by decide +kernel
  have row := List.all_eq_true.mp check _ mem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at row
  intro h s w inv parts past ctx here
  exact weightsNever row.1.1 row.1.2 row.2 inv parts past ctx here

/-- At a live point, a register and a sending phase can be read at the same earlier
anchor. The register comes from the end of its instruction, the phase from its start. -/
theorem resultSource (r : Row) (closed : r.closed = true) (noBytes : r.bytes = [])
    (noHand : r.byHand = []) (noReturns : r.returns = []) (never : ∀ p ∈ r.dead, Never p)
    (quiet : Coverage.syscallRows.all (fun row => !((r.live ++ r.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    ∃ h0, ∃ e : Edge, ∃ w0 i, Invariant installed h0 e.before w0 ∧ Control.selected e.before ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e.before) p) ∧
      (∀ reg ∈ r.regs, s.regValue reg = e.after.regValue reg) ∧
      (∀ f nx, (monAt installed h0).session.phase = .sending f nx →
        (monAt installed h).session.phase = .sending f nx) := by
  have holds := Row.holds_regs r closed (by simp [noHand]) noBytes never inv
  obtain ⟨h0, e, w0, rest, i, split, src, dec, active, anch, regs, _, stay, _⟩ :=
    holds _ (here_capture sel) on
  have st := (after_edge (split ▸ inv.reached)).1
  rw [dec] at st
  refine ⟨h0, e, w0, i, src, active, st, ?_, regs, ?_⟩
  · rcases anch with a | ⟨_, m, _⟩
    · exact a.2
    · simp [noReturns] at m
  · intro f nx phase
    rw [split]
    exact Sub.SealSite.quiet_stretch _ phase (since_quiet quiet (split ▸ inv) dec stay)

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
