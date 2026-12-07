import ProvableZdr.Gate.Proof.AttestCensusGeneric
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-! # The ATTEST site census from its site-specific premises

`attest_site_steps` proves `AttestSiteSteps` from the generic census lemmas
and five premises: PID 1's runs at the site are silent (`AttestRunsSilent`,
one certified row per reachable instruction), PID 1's completions are of
getrandom or NSM ioctl calls with no events (`AttestCompletions`), switching
PID 1 back in is silent (`AttestSwitchInSilent`), no child notification is
pending at the site (`AttestNoNotifyingReply`), and the machine invariant
excludes timerfds (`MachineNoTimerfd`). -/

/-- Site premise: every accepted PID 1 run at the ATTEST site is silent. -/
def AttestRunsSilent (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → MachineInv s → gateSite h s (.run i) = .attest →
    Engine.step P s (.run i) = .next u es → CensusSilent s u es

/-- Site premise: a completion by PID 1 at the ATTEST site (its reply as the
current task, or its resume) carries no events, completes only getrandom or
NSM ioctl calls, and changes the NSM log only by completing an ioctl. -/
def AttestCompletions (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → gateSite h s d = .attest →
    ((∃ answers, d = .reply answers) ∧ s.external.current = some pid1 ∨ ∃ answers, d = .resume pid1 answers) →
    Engine.step P s d = .next u es →
    es = [] ∧ (∀ c, (Edge.mk s d u es).call = some c → c.nr = 16 ∨ c.nr = 318) ∧
      (u.external.drivers.nsmRequests ≠ s.external.drivers.nsmRequests → ∃ c, (Edge.mk s d u es).call = some c ∧ c.nr = 16)

/-- Site premise: scheduling PID 1 in while it is not current is silent. -/
def AttestSwitchInSilent (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w u es}, Invariant installed h s w → MachineInv s → gateSite h s (.schedule pid1) = .attest →
    s.external.current ≠ some pid1 → Engine.step P s (.schedule pid1) = .next u es → CensusSilent s u es

/-- Site premise: with no current task at the ATTEST site, no child
notification is pending. -/
def AttestNoNotifyingReply (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w answers}, Invariant installed h s w → MachineInv s → gateSite h s (.reply answers) = .attest →
    s.external.current = none → s.external.notifyingChild = none

/-- The machine invariant excludes timerfds (`mi.timers`). -/
def MachineNoTimerfd (MachineInv : KernelState → Prop) : Prop :=
  ∀ {s}, MachineInv s → ∀ id opened state, s.external.openFiles.openFiles.get? id = some opened →
    opened.target ≠ .timerfd state

private theorem census_of_silent {s d u es} (call : ∀ c, (Edge.mk s d u es).call ≠ some c)
    (silent : CensusSilent s u es) :
    es = [] ∧ (∀ c, (Edge.mk s d u es).call = some c → c.nr = 16 ∨ c.nr = 318) ∧
      (u.external.drivers.nsmRequests ≠ s.external.drivers.nsmRequests → ∃ c, (Edge.mk s d u es).call = some c ∧ c.nr = 16) :=
  ⟨silent.1,fun c found => (call c found).elim,fun changed => (changed silent.2).elim⟩

theorem attest_site_steps {MachineInv : KernelState → Prop}
    (runs : AttestRunsSilent MachineInv) (completions : AttestCompletions MachineInv)
    (switchIn : AttestSwitchInSilent MachineInv) (notify : AttestNoNotifyingReply MachineInv)
    (timers : MachineNoTimerfd MachineInv) : AttestSiteSteps MachineInv := by
  intro h s w d u es inv mi network turn site step
  have acting := attest_actor site
  cases d with
  | run i => exact census_of_silent (fun c f => by cases f) (runs inv mi site step)
  | reply answers =>
    cases cur : s.external.current with
    | none =>
      have quiet := notify inv mi site cur
      simp [Engine.step,cur,quiet] at step
    | some t =>
      have t1 : t = pid1 := acting t (by simp [actor,cur])
      subst t1
      exact completions inv mi site (.inl ⟨⟨answers,rfl⟩,cur⟩) step
  | resume t answers =>
    have t1 : t = pid1 := acting t rfl
    subst t1
    exact completions inv mi site (.inr ⟨answers,rfl⟩) step
  | schedule t =>
    have t1 : t = pid1 := acting t rfl
    subst t1
    by_cases cur : s.external.current = some pid1
    · exact census_of_silent (fun c f => by cases f) (schedule_current_silent cur step).2
    · exact census_of_silent (fun c f => by cases f) (switchIn inv mi site cur step)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact census_of_silent (fun c f => by cases f) (reap_silent step)
  | trigger file answers =>
    obtain ⟨id,opened,state,found,target⟩ := trigger_needs_timerfd step
    exact (timers mi id opened state found target).elim
  | network id a => cases network

end ProvableZdr.Gate.Proof
