import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Proof.AttestCensusGeneric
import ProvableZdr.Gate.Proof.AttestSiteRows
import ProvableZdr.Gate.Proof.ReadEmission
import ProvableZdr.Gate.Proof.WriteEmission
import ProvableZdr.Gate.Contracts.CallSetup.FrameSwitch
import ProvableZdr.Gate.Contracts.Cleanup.RetryData
import ProvableZdr.Gate.Contracts.Cleanup.RetrySilence
import LinuxUserProofs.VM.Decisions
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-!
# Site census for the wire sites

The READ and WRITE analogue of `AttestSiteSteps`, built on the shared census
layer (`CensusSilent`, `noEmission_of_silent`). An accepted step at a wire site
that completes no call is silent, and a completed call of another syscall
number is quiet; then every emitting step completes a PID-1 call of the site's
number. This discharges `ReadEmittingCall` and `WriteEmittingCall`.

The generic decision kinds are closed here: a timer trigger is impossible under
`MachineInv.timers`, an external reap and a reschedule of the current task are
silent (`reap_silent`, `schedule_current_silent`), and a PID-1 run is silent at
a certified row or a measured SYSCALL (`gate_row_silent`,
`measured_syscall_silent`). What remains per site is `WireSiteRest`.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Wire GateContract

/-- At every site other than launch the acting task, if any, is PID 1. -/
theorem site_actor {h s d site} (atSite : gateSite h s d = site) (off : site ≠ .launch) :
    ∀ t, actor s d = some t → t = pid1 := by
  intro t act
  unfold gateSite at atSite
  simp only [act] at atSite
  apply Classical.byContradiction
  intro other
  have ne : (t != pid1) = true := bne_iff_ne.mpr other
  rw [if_pos ne] at atSite
  exact off atSite.symm

/-- Wire-site census (named premise): at `site`, an accepted step that
completes no call is silent or a child-exit notification, and a completed call
whose number is not `nr` emits nothing. -/
def WireSiteSteps (MachineInv : KernelState → Prop) (site : Site) (nr : Nat) : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → NetworkDecision d = false →
    engineTurn s d = false → gateSite h s d = site → Engine.step P s d = .next u es →
    ((Edge.mk s d u es).call = none → CensusSilent s u es ∨ NotifyEdge s d) ∧
    (∀ c, (Edge.mk s d u es).call = some c → c.nr ≠ nr → NoEmission h s d u es)

/-- Under the census an emitting step completes a PID-1 call of the site's number. -/
theorem emitting_call_of_census {MI : KernelState → Prop} {site nr} (census : WireSiteSteps MI site nr)
    (off : site ≠ .launch) {h s w d u es} (inv : Invariant installed h s w) (mi : MI s)
    (network : NetworkDecision d = false) (turn : engineTurn s d = false) (atSite : gateSite h s d = site)
    (step : Engine.step P s d = .next u es) (emit : Emitting h s d) :
    (∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧ c.nr = nr) ∨ NotifyEdge s d := by
  obtain ⟨silent,other⟩ := census inv mi network turn atSite step
  have loud : ¬ NoEmission h s d u es := by
    unfold Emitting at emit
    rw [step] at emit
    exact emit
  cases call : (Edge.mk s d u es).call with
  | none =>
    rcases silent call with ⟨rfl,log⟩ | edge
    · exact (loud (noEmission_of_silent call (site_actor atSite off) log)).elim
    · exact .inr edge
  | some c =>
    refine .inl ⟨c,rfl,site_actor atSite off c.tid (call_actor call),?_⟩
    apply Classical.byContradiction
    intro ne
    exact loud (other c call ne)

/-! ## The generic decision kinds -/

/-- An accepted timer trigger needs a timerfd, which `MachineInv.timers` excludes. -/
theorem trigger_impossible {s u es file answers} (mi : MachineInv s)
    (step : Engine.step P s (.trigger file answers) = .next u es) : False := by
  obtain ⟨id,opened,state,found,target⟩ := trigger_needs_timerfd step
  exact mi.timers id opened state found target

/-! ## Generic kernel facts for `restore` and `noCall` -/

/-- With no current task and no child notification pending, a reply is rejected. -/
theorem reply_without_current {s u es answers} (cur : s.external.current = none)
    (notify : s.external.notifyingChild = none)
    (step : Engine.step P s (.reply answers) = .next u es) : False := by
  simp [Engine.step,cur,notify] at step

/-- A resume that names no blocked call is rejected. -/
theorem resume_without_call {s u es t answers} (step : Engine.step P s (.resume t answers) = .next u es)
    (call : (Edge.mk s (.resume t answers) u es).call = none) : False := by
  have rejected := LinuxUserProofs.VM.engine_resume_notBlocked (p := P) (s := s) t answers (by
    intro task found entry wait blocked
    simp [Edge.call,found,blocked] at call)
  rw [rejected] at step
  cases step

/-- Replies that complete no call (named premises, shared): a child-exit
notification to PID 1 and PID 1's own exit, exec or start stage are silent.
A resume that completes no call is rejected (`resume_without_call`). -/
structure NoCallSilent : Prop where
  stage : ∀ {h s w answers u es}, Invariant installed h s w → MachineInv s →
    s.external.current = some pid1 → s.external.pendingSyscall? pid1 = none →
    Engine.step P s (.reply answers) = .next u es → CensusSilent s u es

theorem noCall_silent (silent : NoCallSilent) {h s w d u es site} (inv : Invariant installed h s w)
    (mi : MachineInv s) (atSite : gateSite h s d = site) (off : site ≠ .launch)
    (kind : (∃ a, d = .reply a) ∨ (∃ t a, d = .resume t a)) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = none) : CensusSilent s u es ∨ NotifyEdge s d := by
  rcases kind with ⟨a,rfl⟩ | ⟨t,a,rfl⟩
  · cases cur : s.external.current with
    | none =>
      cases notify : s.external.notifyingChild with
      | none => exact (reply_without_current cur notify step).elim
      | some _ => exact .inr ⟨cur,by simp [notify],a,rfl⟩
    | some t =>
      obtain rfl := site_actor atSite off t (by simp [actor,cur])
      have pending : s.external.pendingSyscall? pid1 = none := by
        cases p : s.external.pendingSyscall? pid1 with
        | none => rfl
        | some caller => simp [Edge.call,cur,p] at call
      exact .inl (silent.stage inv mi cur pending step)
  · exact (resume_without_call step call).elim

end ProvableZdr.Gate.Proof
