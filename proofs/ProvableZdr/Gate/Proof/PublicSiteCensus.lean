import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Contracts.Reply.WrapperIssue
import ProvableZdr.Gate.Proof.PublicSiteEmissions
import ProvableZdr.Gate.Proof.Machine.Invariant

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire

section
variable (reached : type_of% @reached_machineInv) (preserve : type_of% @machineInv_step)
  (arrival : type_of% @cut_arrival) (fields : type_of% @effect_machine_fields)

include reached preserve arrival fields

theorem quiet_other_of_wire_site {site nr h s w d u es} (census : WireSiteSteps MachineInv site nr)
    (parent : site ≠ .launch) (inv : Invariant installed h s w)
    (net : NetworkDecision d = false) (turn : engineTurn s d = false)
    (atSite : gateSite h s d = site) (step : Engine.step P s d = .next u es)
    (other : ¬ ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧ c.nr = nr) :
    es.filterMap installed.vsock.output = [] ∧ Effect installed h w ⟨s,d,u,es⟩ w ∧
      (installed.nsm.observe ⟨s,d,u,es⟩).1 = [] := by
  have mi := reached inv
  have quiet : NoEmission h s d u es := by
    apply Classical.byContradiction
    intro loud
    have emitting : Emitting h s d := by simpa only [Emitting,step] using loud
    rcases emitting_call_of_census census parent inv mi net turn atSite step emitting with call | notify
    · exact other call
    · obtain ⟨_,facts⟩ := mi.procs
      have pending := notify.2.1
      rw [facts.noNotification] at pending
      cases pending
  have target := preserve inv mi step
  obtain ⟨effect,_,silent⟩ := fields inv mi target step quiet (arrival inv mi target step quiet)
  exact ⟨quiet.1,effect,silent⟩

end

end ProvableZdr.Gate.Proof
