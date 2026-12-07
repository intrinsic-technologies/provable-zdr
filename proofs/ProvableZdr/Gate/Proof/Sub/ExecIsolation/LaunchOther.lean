import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ParentNoCall
import ProvableZdr.Gate.Proof.QuietCore
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry

/-!
# `launchChild.other`: the launch site away from the wrapper's `syscall`

`GateContract.launchChild.other` (`Proof/Release.lean`) is every accepted launch decision that is
not covered, not the wrapper's `syscall` instruction and not an interrupted PID-1 sleep. The
launch site is the only site with two actors (`gateSite`): a task other than PID 1 that is not in
`/engine`, at any time, and PID 1 between the launch entry and the next site entry.

* PID 1 (or no task) without a completed call: `parent_noCall_quiet`, proved here. Such an edge is
  silent (`ReceiveEndSilent`), so it is quiet.
* A child outside `/engine`: either the edge emits nothing, and then it is quiet, or it has the
  child-edge facts of `child_effect` (`Proof/Engine.lean`), which let the child's exit event and
  output accumulate. `LaunchChildEdges` states this as a hypothesis.
* PID 1 completing a call (`pipe2`, the input write and close, `clock_gettime`, `fork`, and the
  calls resumed from a block): `LaunchParentCalls`, a hypothesis.

`launch_other` is the leaf's statement from the two hypotheses.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- A launch decision of PID 1, or of no task, that completes no call is quiet. -/
theorem parent_noCall_quiet {h s w d} (inv : Invariant installed h s w)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (parent : ∀ t, actor s d = some t → t = pid1)
    (noCall : ∀ u es, Engine.step P s d = .next u es → (Edge.mk s d u es).call = none) :
    GateCase.Quiet h s w d := by
  have mi : MachineInv s := reached_machineInv inv
  apply quiet_of_nonemitting stepSafe machineInv_step cut_arrival inv mi effect_machine_fields
  · intro emit
    unfold Emitting at emit
    cases hs : Engine.step P s d with
    | reject | gap _ | brokenInvariant _ => simp [hs] at emit
    | next u es =>
      rw [hs] at emit
      exact emit (parent_noCall_noEmission mi net parent hs (noCall u es hs))
  · exact engine
  · exact net

/-- Premise (child-outcome, part (i)): an accepted edge of a task other than
PID 1 outside `/engine` either emits nothing, or has the child-edge facts of `child_effect`
(silent socket and NSM log, the monitor still valid, and the machine cuts, overflow cleanup and
refinement at the successor). The second arm is for the child's exit, whose event extends
`Received.endings`. -/
def LaunchChildEdges : Prop :=
  ∀ {h s w d u es} {tid : Tid}, Invariant installed h s w → MachineInv s →
    NetworkDecision d = false → engineTurn s d = false → actor s d = some tid → tid ≠ pid1 →
    ¬GateCase.Covered h s d → Engine.step P s d = .next u es →
    NoEmission h s d u es ∨ ChildFacts h w ⟨s, d, u, es⟩

/-- NEEDS the launch owner's per-call effects, part (iii): an accepted edge of PID 1 at the
launch site that completes or resumes a call (`pipe2` 293, the input write 1 and close 3,
`clock_gettime` 228, `fork` 57) has a successor effect within the launch policy and asks the NSM
nothing. -/
def LaunchParentCalls : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s →
    NetworkDecision d = false → engineTurn s d = false → siteAt h s = .launch →
    (∀ t, actor s d = some t → t = pid1) → ¬GateCase.Covered h s d →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
    ∃ v, Effect installed h w ⟨s, d, u, es⟩ v ∧
      SitePolicy .launch (planned installed h w) (planned installed (h ++ [⟨s, d, u, es⟩]) v) ∧
      (installed.nsm.observe ⟨s, d, u, es⟩).1 = []

/-- `GateContract.launchChild.other` from parts (i) and (iii). The wrapper and sleep-interrupt
exclusions of the leaf are not needed: the first is an instruction, which completes no call, and
the second is rejected. -/
theorem launch_other (child : LaunchChildEdges) (calls : LaunchParentCalls)
    (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (inv : Invariant installed h s w) (net : NetworkDecision d = false)
    (gate : engineTurn s d = false) (site : gateSite h s d = .launch)
    (covered : ¬GateCase.Covered h s d) : GatePost .launch h s w d := by
  have mi : MachineInv s := reached_machineInv inv
  by_cases own : ∀ t, actor s d = some t → t = pid1
  · have owner : siteAt h s = .launch := by
      unfold gateSite at site
      split at site
      · rename_i tid act
        obtain rfl := own tid act
        simpa using site
      · exact site
    by_cases noCall : ∀ u es, Engine.step P s d = .next u es → (Edge.mk s d u es).call = none
    · exact GateCase.post_of_quiet .launch (parent_noCall_quiet inv net gate own noCall)
    · obtain ⟨u, rest⟩ := Classical.not_forall.mp noCall
      obtain ⟨es, rest⟩ := Classical.not_forall.mp rest
      obtain ⟨step, some⟩ := Classical.not_imp.mp rest
      obtain ⟨c, call⟩ := Option.ne_none_iff_exists'.mp some
      obtain ⟨v, effect, policy, silent⟩ := calls inv mi net gate owner own covered step call
      unfold GatePost
      rw [step]
      exact ⟨v, effect, policy, fun asked => (asked silent).elim⟩
  · obtain ⟨tid, rest⟩ := Classical.not_forall.mp own
    obtain ⟨act, other⟩ := Classical.not_imp.mp rest
    have safe := stepSafe (h := h) (s := s) (d := d) net gate inv
    unfold GatePost
    cases step : Engine.step P s d with
    | reject => trivial
    | gap g => simpa [step] using safe
    | brokenInvariant why => simp [step] at safe
    | next u es =>
      rcases child inv mi net gate act other covered step with quiet | facts
      · have target := machineInv_step inv mi step
        have cut := cut_arrival inv mi target step quiet
        obtain ⟨effect, plan, silent⟩ := effect_machine_fields inv mi target step quiet cut
        exact ⟨w, effect, .inl plan, fun asked => (asked silent).elim⟩
      · obtain ⟨out, log⟩ := facts.frame.isolated
        exact ⟨w, child_effect inv facts, .inl (QuietCore.keptPlan (e := ⟨s, d, u, es⟩) w out),
          fun asked => (asked (congrArg Prod.fst (nsm_silent (e := ⟨s, d, u, es⟩) log))).elim⟩

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
