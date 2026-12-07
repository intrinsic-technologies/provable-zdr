import ProvableZdr.Gate.Contracts.Boot.Initial
import ProvableZdr.Gate.Contracts.Boot.MarkerObservation
import ProvableZdr.Gate.Contracts.Boot.IoLedger
import ProvableZdr.Gate.Contracts.Boot.AttestPhase
import ProvableZdr.Gate.Contracts.Boot.EmissionEffect
import ProvableZdr.Gate.Contracts.Boot.SocketAction
import ProvableZdr.Gate.Proof.Files.Caller
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.SiteCase

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

/-- Forward facts at an observable boot socket transition. The byte, routing,
socket history and return value are those of the accepted edge. -/
structure EmissionStep (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (u : KernelState) (es : List Event) : Prop where
  packet : ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧ SocketAction h ⟨s,d,u,es⟩ c
  log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests
  phase : (monAt installed h).session.phase = .attest
  cuts : MachineCuts installed (h ++ [⟨s,d,u,es⟩]) u w
  refined : Refinement installed (h ++ [⟨s,d,u,es⟩]) u w

theorem EmissionStep.post {h s w d u es} (facts : EmissionStep h s w d u es)
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (edge : EdgeFacts installed ⟨s,d,u,es⟩) (next : MachineInv u) : GatePost .boot h s w d := by
  obtain ⟨c,call,pid,packet⟩ := facts.packet
  obtain ⟨idle,live⟩ := attest_phase facts.phase
  have actor := (Files.actor_of_call call).trans (congrArg some pid)
  obtain ⟨ch,raw,sources,monitor,nr⟩ := packet.observe inv.endpoint.channels call pid actor
    facts.log facts.phase idle live
  have ns := congrArg Prod.fst (nsm_silent (e := ⟨s,d,u,es⟩) facts.log)
  obtain ⟨effect,plan⟩ := emission_effect inv edge facts.cuts facts.refined
    next.pid1.pid1Quiet next.pid1.pid1Process next.pid1.noKvm ch raw sources ns monitor idle
    (fun observed eq => by cases Option.some.inj (eq.symm.trans call); exact nr)
  unfold GatePost
  rw [step]
  exact ⟨w,effect,Or.inl plan,fun submitted => (submitted ns).elim⟩

/-- Classification must account for quiet marker and NSM reads as well as
accepted socket transitions on entry and on resume. -/
def EmissionCoverage : Prop := ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
  h ≠ [] → ¬ GateCase.Covered h s d → NetworkDecision d = false →
  engineTurn s d = false → gateSite h s d = .boot →
  Engine.step P s d = .next u es → NoEmission h s d u es ∨ EmissionStep h s w d u es

theorem siteEmission_of_coverage (coverage : EmissionCoverage)
    (edge : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → EdgeFacts installed ⟨s,d,u,es⟩)
    (next : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u) : SiteEmission MachineInv .boot := by
  intro h s w d u es inv mi network turn site step emits
  by_cases empty : h = []
  · subst h; exact GateCase.post_of_quiet .boot (initial_quiet inv d)
  by_cases known : GateCase.Covered h s d
  · exact GateCase.post_of_quiet .boot (GateCase.quiet_of_covered inv known)
  rcases coverage inv mi empty known network turn site step with silent | facts
  · have changed : ¬ NoEmission h s d u es := by simpa [Emitting,step] using emits
    exact (changed silent).elim
  · exact facts.post inv step (edge inv mi step) (next inv mi step)

end ProvableZdr.Gate.Proof.Boot
