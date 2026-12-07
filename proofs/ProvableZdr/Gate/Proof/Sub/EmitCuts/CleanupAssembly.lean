/- The leaf `terminalCleanup.notReleaseTurn_of_source` from C1 and the C2 inputs. -/
import ProvableZdr.Gate.Proof.CleanupSite
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Wire.SiteCallOrigin
import ProvableZdr.Gate.Proof.Invariant.TimerWaitSource
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Classify
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Arrival
import ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn

/-! # The cleanup leaf from C1 and C2

`Cleanup.notReleaseTurn_of_callCuts` with its `issue` premise discharged
(`issuedCall_of_emitting`) and its `arrive` premise replaced by `CleanupReturn.cleanupArrival`
at the issued call. The machine-level arguments (`stepSafe`, `advance`, `cut_arrival`,
`effect_machine_fields`, `edgeFacts`) are the theorems of `Machine/Invariant.lean` with those
names (`advance` is `machineInv_step`, `edgeFacts` is `effect_edge_facts`); they are wired where
that module is imported. -/

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs
open Cleanup (ReleaseTurn IssuedCall InputClose)

/-- The per-edge `CleanupInputs` under the leaf's hypotheses at an issued call. -/
def CleanupInputsAt : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → (∀ e ∈ h, MachineInv e.before) →
    NetworkDecision d = false → engineTurn s d = false → gateSite h s d = .cleanup →
    ¬ ReleaseTurn s d → Engine.step P s d = .next u es → Emitting h s d →
    ¬ GateCase.Covered h s d → IssuedCall h ⟨s, d, u, es⟩ c → CleanupInputs h s d u es c

theorem notReleaseTurn_of_inputs
    (stepSafe : ∀ {h s d}, NetworkDecision d = false → engineTurn s d = false → StepSafe h s d)
    (advance : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (cut_arrival : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → MachineInv u →
      Engine.step P s d = .next u es → NoEmission h s d u es → CutArrival h s d u es w)
    (effect_machine_fields : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      MachineInv u → Engine.step P s d = .next u es → NoEmission h s d u es →
      CutArrival h s d u es w →
      Effect installed h w ⟨s,d,u,es⟩ w ∧
        planned installed (h ++ [⟨s,d,u,es⟩]) w = planned installed h w ∧
        (installed.nsm.observe ⟨s,d,u,es⟩).1 = [])
    (edgeFacts : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      MachineInv u → Engine.step P s d = .next u es → EdgeFacts installed ⟨s,d,u,es⟩)
    (issuedPc : Cleanup.C1.CleanupIssuedPc) (pauseWaits : Cleanup.C1.PauseWaitsAt)
    (c1 : Cleanup.C1.C1Classify) (inputs : CleanupInputsAt)
    {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    (inv : Invariant installed h s w) (src : ProvableZdr.Gate.Proof.SourceFacts h s)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (site : gateSite h s d = .cleanup) (cut : ¬ ReleaseTurn s d) :
    GatePost .cleanup h s w d := by
  by_cases covered : GateCase.Covered h s d
  · exact GateCase.post_of_quiet .cleanup (GateCase.quiet_of_covered inv covered)
  have mi := src.machine
  have owner := gateSite_parent_of_ne_launch site (by decide)
  by_cases terminal : ReleaseTurn s d
  · exact GateCase.post_of_quiet .cleanup (Cleanup.release_turn_or_count inv owner (.inl terminal))
  cases step : Engine.step P s d with
  | reject => simp [GatePost,step]
  | gap g =>
    have safe := stepSafe (h := h) (s := s) (d := d) net engine inv
    simpa [GatePost,StepSafe,step] using safe
  | brokenInvariant why =>
    have safe := stepSafe (h := h) (s := s) (d := d) net engine inv
    simp [step] at safe
  | next u es =>
    by_cases emit : Emitting h s d
    · obtain ⟨c, issued⟩ := Cleanup.issuedCall_of_emitting inv mi src.prefixMachine net site cut step emit
      have target := advance inv mi step
      have nr := issued_number issuedPc pauseWaits inv mi target net engine site step emit covered issued
      obtain ⟨cuts, refined⟩ := cleanupArrival inv mi site step issued.observed issued.parent nr
        (inputs inv mi src.prefixMachine net engine site cut step emit covered issued)
      have frame : Cleanup.EmissionFrame h w ⟨s,d,u,es⟩ :=
        Cleanup.EmissionFrame.of_machine target (edgeFacts inv mi target step) cuts refined
      by_cases closed : InputClose h ⟨s,d,u,es⟩
      · obtain ⟨effect,plan,silent⟩ := Cleanup.inputClose_effect inv frame closed
        unfold GatePost
        rw [step]
        exact ⟨w,effect,Or.inl plan,fun emitted => (emitted silent).elim⟩
      · exact Cleanup.emitting_post inv mi step frame
          (Cleanup.classify_of_case issued
            (c1 inv mi target net engine site step emit covered issued closed))
    · have quiet := quiet_of_nonemitting stepSafe advance cut_arrival inv mi
        effect_machine_fields emit engine net
      exact GateCase.post_of_quiet .cleanup quiet

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
