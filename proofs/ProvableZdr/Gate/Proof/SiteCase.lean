import ProvableZdr.Gate.Proof.GateCase

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/- An accepted edge is non-emitting when the observable fields used by the
   generic quiet effect are unchanged. This includes socket receive history,
   because a heartbeat or peer read can change ChannelFacts without output.
   The monitor position advances once for every accepted edge, so it is
   intentionally excluded from this comparison. -/
def NoEmission (h : List Edge) (s : KernelState) (d : Decision)
    (u : KernelState) (es : List Event) : Prop :=
  let e := Edge.mk s d u es
  es.filterMap installed.vsock.output = [] ∧
    installed.nsm.observe e = ([],[]) ∧
    rxAt installed (h ++ [e]) = rxAt installed h ∧
    socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) ∧
    monAt installed (h ++ [e]) =
      {monAt installed h with pos := (monAt installed h).pos + 1}

/- Emitting is defined only for accepted successors. Rejections, environmental
   gaps and broken-invariant results are classified by StepSafe below. -/
def Emitting (h : List Edge) (s : KernelState) (d : Decision) : Prop :=
  match Engine.step P s d with
  | .next u es => ¬ NoEmission h s d u es
  | .reject | .gap _ | .brokenInvariant _ => False

/- The owner of a site only handles an emitting successor. -/
def SiteEmission (MachineInv : KernelState → Prop) (site : Site) : Prop :=
  ∀ h s w d u es, Invariant installed h s w → MachineInv s →
    NetworkDecision d = false → engineTurn s d = false → gateSite h s d = site →
    Engine.step P s d = .next u es → Emitting h s d →
    GatePost site h s w d

/- This is the shared stopping-result premise. It deliberately includes the
   source invariant because a broken-invariant result has no endpoint to use.
   Both uses below take it only for a decision that is neither a network event
   nor an engine turn, which is the form the hypotheses ask for. -/
def StepSafe (h : List Edge) (s : KernelState) (d : Decision) : Prop :=
  ∀ {w}, Invariant installed h s w →
    match Engine.step P s d with
    | .brokenInvariant _ => False
    | .gap g => g.isEnvironment = true
    | _ => True

/-- The stopping cases in the order used by the release contracts. -/
theorem StepSafe.stopped {h s w d} (safe : StepSafe h s d) (inv : Invariant installed h s w) :
    match Engine.step P s d with
    | .gap g => g.isEnvironment = true
    | .brokenInvariant _ => False
    | _ => True := by
  have result := safe inv
  cases eq : Engine.step P s d <;> simpa only [eq] using result

/-- A quiet edge preserves the machine cuts for the cursor carried by its source invariant. -/
def CutArrival (h : List Edge) (s : KernelState) (d : Decision)
    (u : KernelState) (es : List Event) (w : Cursor) : Prop :=
  MachineCuts installed h s w →
    MachineCuts installed (h ++ [Edge.mk s d u es]) u w

/- MachineInv is a parameter until its structure is published.
   The source state is supplied by the preservation induction, while the
   target state is supplied by its step bundle. -/
theorem quiet_of_nonemitting {MachineInv : KernelState → Prop}
    (stepSafe : ∀ {h s d}, NetworkDecision d = false → engineTurn s d = false → StepSafe h s d)
    (machineInv_step : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (cut_arrival : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      MachineInv u → Engine.step P s d = .next u es → NoEmission h s d u es →
      CutArrival h s d u es w)
    {h s w d} (inv : Invariant installed h s w) (mi : MachineInv s)
    (effect_machine_fields : ∀ {h s w d u es},
      Invariant installed h s w → MachineInv s → MachineInv u →
      Engine.step P s d = .next u es → NoEmission h s d u es → CutArrival h s d u es w →
      Effect installed h w ⟨s,d,u,es⟩ w ∧
        planned installed (h ++ [⟨s,d,u,es⟩]) w = planned installed h w ∧
        (installed.nsm.observe ⟨s,d,u,es⟩).1 = [])
    (quiet : ¬ Emitting h s d)
    (turn : engineTurn s d = false) (network : NetworkDecision d = false) :
    GateCase.Quiet h s w d := by
  by_cases covered : GateCase.Covered h s d
  · exact GateCase.quiet_of_covered inv covered
  cases result : Engine.step P s d with
  | reject => simp [GateCase.Quiet,result]
  | gap g =>
    have safe := stepSafe (h := h) (s := s) (d := d) network turn inv
    simpa [GateCase.Quiet,StepSafe,result] using safe
  | brokenInvariant why =>
    have safe := stepSafe (h := h) (s := s) (d := d) network turn inv
    exact (by simpa [GateCase.Quiet,StepSafe,result] using safe)
  | next u es =>
    have free : NoEmission h s d u es := by
      apply Classical.byContradiction
      intro bad
      apply quiet
      simp [Emitting,result,bad]
    let target := machineInv_step inv mi result
    let cut := cut_arrival inv mi target result free
    obtain ⟨effect,plan,nsm⟩ := effect_machine_fields inv mi target result free cut
    unfold GateCase.Quiet
    rw [result]
    exact ⟨effect,plan,nsm⟩

def MachineGateCase (MachineInv : KernelState → Prop) (site : Site) : Prop :=
  ∀ h s w d, Invariant installed h s w → MachineInv s →
    NetworkDecision d = false → engineTurn s d = false → gateSite h s d = site →
    GatePost site h s w d

theorem siteCase {MachineInv : KernelState → Prop}
    (stepSafe : ∀ {h s d}, NetworkDecision d = false → engineTurn s d = false → StepSafe h s d)
    (machineInv_step : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (cut_arrival : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      MachineInv u → Engine.step P s d = .next u es → NoEmission h s d u es →
      CutArrival h s d u es w)
    (effect_machine_fields : ∀ {h s w d u es},
      Invariant installed h s w → MachineInv s → MachineInv u →
      Engine.step P s d = .next u es → NoEmission h s d u es → CutArrival h s d u es w →
      Effect installed h w ⟨s,d,u,es⟩ w ∧
        planned installed (h ++ [⟨s,d,u,es⟩]) w = planned installed h w ∧
        (installed.nsm.observe ⟨s,d,u,es⟩).1 = [])
    (site : Site) (emit : SiteEmission MachineInv site) : MachineGateCase MachineInv site := by
  intro h s w d inv mi network turn atSite
  cases step : Engine.step P s d with
  | reject => simp [GatePost,step]
  | gap g =>
    have safe := stepSafe (h := h) (s := s) (d := d) network turn inv
    simpa [GatePost,StepSafe,step] using safe
  | brokenInvariant why =>
    have safe := stepSafe (h := h) (s := s) (d := d) network turn inv
    exact (by simpa [GatePost,StepSafe,step] using safe)
  | next u es =>
    by_cases emitting : Emitting h s d
    · exact emit h s w d u es inv mi network turn atSite step emitting
    · exact GateCase.post_of_quiet site
        (quiet_of_nonemitting stepSafe machineInv_step cut_arrival inv mi
          effect_machine_fields emitting turn network)

end ProvableZdr.Gate.Proof
