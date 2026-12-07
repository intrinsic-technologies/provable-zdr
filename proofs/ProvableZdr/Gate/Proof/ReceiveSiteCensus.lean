import ProvableZdr.Gate.Proof.WireCensus
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The census of the receive sites

`site_census` proves, for any gate site other than `.launch`, that every accepted decision which
completes no system call is silent (no events, NSM log kept) or is a child-exit notification.
The decision kinds are closed by the shared census layer: `gate_row_silent`,
`measured_syscall_silent`, `schedule_current_silent` and `reap_silent`, and
`restore_silent`, `noCall_silent` and `trigger_impossible`.  It takes the two shared premises
`Pid1SwitchIn` and `NoCallSilent` and one site premise:

* `SiteRunCovered site rows`: PID 1's runs at the site are at certified rows, at a measured
  SYSCALL, or silent otherwise (REP string rows, crypto executions).  This becomes a region
  statement over the shared forward census.

A child-exit notification is an emitting edge (`NotifyEdge.lean`), so the request and
finish emission obligations take the shared `NotifyPost` for it, together with
`SiteNoCompletedCall`, the REQ/END handler's program position. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Site premise (reachability, over the shared forward census): every accepted PID 1 run at the
site is at one of `rows`, at a measured SYSCALL, or silent for another reason (REP string rows,
crypto executions). -/
def SiteRunCovered (site : Site) (rows : List GateEffectSite) : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs} {es : List Event},
    Invariant installed h s w → MachineInv s → gateSite h s (.run i) = site →
    Engine.step P s (.run i) = .next u es →
    (∃ row ∈ rows, s.RIP = row.pc) ∨ s.RIP ∈ syscallPCs ∨ CensusSilent s u es

/-- Every accepted gate decision at the site that completes no system call is silent. -/
def SiteCensus (site : Site) : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event},
    Invariant installed h s w → MachineInv s → NetworkDecision d = false →
    engineTurn s d = false → gateSite h s d = site → Engine.step P s d = .next u es →
    (Edge.mk s d u es).call = none → CensusSilent s u es ∨ NotifyEdge s d

/-- PID 1's runs at a covered site are silent. -/
theorem site_runs_silent {site : Site} {rows : List GateEffectSite} (parent : site ≠ .launch)
    (covered : SiteRunCovered site rows)
    {h : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs} {es : List Event}
    (inv : Invariant installed h s w) (mi : MachineInv s) (atSite : gateSite h s (.run i) = site)
    (step : Engine.step P s (.run i) = .next u es) : CensusSilent s u es := by
  have cur : s.external.current = some pid1 := by
    cases c : s.external.current with
    | none => simp [Engine.step, c] at step
    | some t => rw [site_actor atSite parent t (by simp [actor, c])]
  have active := run_selected cur step
  have m := inv.endpoint.refined.machine
  rcases covered inv mi atSite step with ⟨row, _, atPC⟩ | placed | silent
  · exact gate_row_silent row m active atPC step
  · exact measured_syscall_silent m active placed step
  · exact silent

/-- Program position of the REQ/END handler (with the transfer census):
no accepted decision at the site completes a system call.  PID 1 reaches none of the 26 measured
SYSCALL sites between 0x400e89 and the next site marker. -/
def SiteNoCompletedCall (site : Site) : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event},
    Invariant installed h s w → MachineInv s → NetworkDecision d = false →
    engineTurn s d = false → gateSite h s d = site → Engine.step P s d = .next u es →
    (Edge.mk s d u es).call = none

/-- A silent edge without a completed call at a parent site is not emitting. -/
theorem not_emitting_of_census {site : Site} (parent : site ≠ .launch)
    {h : List Edge} {s u : KernelState} {d : Decision} {es : List Event}
    (atSite : gateSite h s d = site) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = none) (silent : CensusSilent s u es) :
    ¬ Emitting h s d := by
  obtain ⟨events, log⟩ := silent
  subst events
  intro emitting
  have quiet : NoEmission h s d u [] :=
    Proof.noEmission_of_silent call (site_actor atSite parent) log
  have loud : ¬ NoEmission h s d u [] := by
    simpa [Emitting, step] using emitting
  exact loud quiet

/-- At a site whose decisions complete no call, an emitting decision is a child-exit
notification, and `NotifyPost` supplies its site post. -/
theorem emission_of_census {site : Site} (parent : site ≠ .launch) (census : SiteCensus site)
    (noCall : SiteNoCompletedCall site) (notify : NotifyPost MachineInv) :
    SiteEmission MachineInv site := by
  intro h s w d u es inv mi network turn atSite step emitting
  have call := noCall inv mi network turn atSite step
  rcases census inv mi network turn atSite step call with silent | edge
  · exact (not_emitting_of_census parent atSite step call silent emitting).elim
  · exact notify inv mi atSite parent edge step

/-- The request site's emission obligation from its census and program position. -/
theorem receiveRequestEmission (census : SiteCensus .request)
    (noCall : SiteNoCompletedCall .request) (notify : NotifyPost MachineInv) :
    SiteEmission MachineInv .request :=
  emission_of_census (by decide) census noCall notify

/-- The finish site's emission obligation from its census and program position. -/
theorem receiveFinishEmission (census : SiteCensus .finish)
    (noCall : SiteNoCompletedCall .finish) (notify : NotifyPost MachineInv) :
    SiteEmission MachineInv .finish :=
  emission_of_census (by decide) census noCall notify

end ProvableZdr.Gate.Proof.Receive
