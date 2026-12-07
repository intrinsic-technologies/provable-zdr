import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Wire.AttestEffect

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Wire

/-! # The ATTEST site's emitting steps

`attest_site_emission` closes `SiteEmission MachineInv .attest` up to named
premises. The classification of emitting steps (`attest_emitting_calls`)
uses one site census, `AttestSiteSteps`: at the ATTEST site an accepted step
carries no events, completes only getrandom (318) or NSM ioctl (16) calls,
and changes the NSM request log only by completing an ioctl. Then an
emitting step completes a 318 or 16 call, and a run never emits
(`attest_run_quiet`), because a run edge has no call and a silent edge emits
nothing (`noEmission_of_silent`).

Each emitting completion then has its `GatePost` from `attest_return_effect`.
The facts after the step are named premises (`AttestReturnPhase`,
`AttestReturnValid`, `AttestIoctlNsmOk`, `AttestReturnCuts`,
`AttestReturnRefinement`, `AttestReturnMachineFields`); integration binds
them. For a getrandom completion the NSM request facts follow from the
source endpoint (`attest_draw_nsm_ok`). -/

theorem edge_actor (s d u es) : (Edge.mk s d u es).actor = actor s d := by
  cases d <;> rfl

/-- Outside the launch site, the acting task is PID 1 or there is none. -/
theorem attest_actor {h s d} (site : gateSite h s d = .attest) : ∀ t, actor s d = some t → t = pid1 := by
  intro t act
  unfold gateSite at site
  simp only [act] at site
  apply Classical.byContradiction
  intro other
  have ne : (t != pid1) = true := bne_iff_ne.mpr other
  rw [if_pos ne] at site
  cases site

/-- An accepted edge with no call and no events that leaves the NSM request
log unchanged emits nothing, when no task other than PID 1 acts. -/
theorem noEmission_of_silent {h s d u} (call : (Edge.mk s d u []).call = none)
    (acting : ∀ t, actor s d = some t → t = pid1)
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) : NoEmission h s d u [] := by
  have nsm : installed.nsm.observe ⟨s,d,u,[]⟩ = ([],[]) := nsm_silent (e := ⟨s,d,u,[]⟩) log
  have observed : observe installed (monAt installed h) ⟨s,d,u,[]⟩ = monAt installed h := by
    simp [observe,call,nsm]
  refine ⟨rfl,nsm,?_,?_,?_⟩
  · simp only [rxAt,received,history,List.filterMap_append,List.flatMap_append]
    simp [call,nsm]
    intro t act
    rw [edge_actor] at act
    obtain rfl := acting t act
    intro x g
    simp [guard,failure,Alternative.failure] at g
  · simp [socketHistory,history,List.foldl_append,call]
  · have fold : monAt installed (h ++ [⟨s,d,u,[]⟩]) =
        {(observe installed (monAt installed h) ⟨s,d,u,[]⟩) with pos := (monAt installed h).pos + 1} := by
      simp only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [fold,observed]

/-- Site census (named premise). At the ATTEST site an accepted step
carries no events, every call it completes is a getrandom (318) or an NSM
ioctl (16), and it changes the NSM request log only by completing an ioctl. -/
def AttestSiteSteps (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → NetworkDecision d = false →
    engineTurn s d = false → gateSite h s d = .attest → Engine.step P s d = .next u es →
    es = [] ∧ (∀ c, (Edge.mk s d u es).call = some c → c.nr = 16 ∨ c.nr = 318) ∧
    (u.external.drivers.nsmRequests ≠ s.external.drivers.nsmRequests → ∃ c, (Edge.mk s d u es).call = some c ∧ c.nr = 16)

/-- An emitting step at the ATTEST site completes a getrandom or NSM ioctl
call with no events; a getrandom completion leaves the NSM log unchanged. -/
theorem attest_emitting_calls {MachineInv : KernelState → Prop} (census : AttestSiteSteps MachineInv)
    {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s) (network : NetworkDecision d = false)
    (turn : engineTurn s d = false) (site : gateSite h s d = .attest) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) :
    es = [] ∧ ∃ c, (Edge.mk s d u es).call = some c ∧ (c.nr = 16 ∨ c.nr = 318) ∧
      (c.nr = 318 → u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) := by
  obtain ⟨empty,calls,logged⟩ := census inv mi network turn site step
  subst empty
  refine ⟨rfl,?_⟩
  cases call : (Edge.mk s d u []).call with
  | none =>
    exfalso
    by_cases log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests
    · have quiet := noEmission_of_silent (h := h) call (attest_actor site) log
      unfold Emitting at emit
      rw [step] at emit
      exact emit quiet
    · obtain ⟨c,some,_⟩ := logged log
      rw [call] at some
      cases some
  | some c =>
    refine ⟨c,rfl,calls c call,fun n318 => ?_⟩
    apply Classical.byContradiction
    intro log
    obtain ⟨c',some,n16⟩ := logged log
    rw [call] at some
    cases some
    rw [n318] at n16
    cases n16

/-- An emitting completion of a getrandom or NSM ioctl call at the ATTEST site. -/
structure AttestReturnEdge (MachineInv : KernelState → Prop) (h : List Edge) (s : KernelState) (w : Cursor)
    (d : Decision) (u : KernelState) (es : List Event) (c : Call) : Prop where
  inv : Invariant installed h s w
  machine : MachineInv s
  network : NetworkDecision d = false
  turn : engineTurn s d = false
  site : gateSite h s d = .attest
  step : Engine.step P s d = .next u es
  emitting : Emitting h s d
  call : (Edge.mk s d u es).call = some c
  number : c.nr = 16 ∨ c.nr = 318
  empty : es = []

/-- Named premise: before such a completion the monitor's session is in its
NSM or drawing phase. -/
def AttestReturnPhase (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c →
    (∃ key, (monAt installed h).session.phase = .nsm key) ∨
      ∃ nonce n, (monAt installed h).session.phase = .drawing nonce n

/-- Named premise: the monitor is valid after such a completion. -/
def AttestReturnValid (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c →
    (monAt installed (h ++ [⟨s,d,u,es⟩])).valid = true

/-- Named premise: after an NSM ioctl completion the logged NSM requests are
correct (`attest_emitting_submission` supplies it for the measured ioctl). -/
def AttestIoctlNsmOk (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c → c.nr = 16 →
    NSMRequestsOk installed (history (h ++ [⟨s,d,u,es⟩])) (rxAt installed (h ++ [⟨s,d,u,es⟩]))

/-- Named premise: the machine cuts after such a completion, at the same cursor. -/
def AttestReturnCuts (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c →
    MachineCuts installed (h ++ [⟨s,d,u,es⟩]) u w

/-- Named premise: the refinement after such a completion, at the same cursor. -/
def AttestReturnRefinement (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c →
    Refinement installed (h ++ [⟨s,d,u,es⟩]) u w

/-- Named premise: the edge facts and PID 1 machine fields of such a completion. -/
def AttestReturnMachineFields (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c →
    EdgeFacts installed ⟨s,d,u,es⟩ ∧ Cleanup.Pid1SignalsQuiet u.external ∧
      Pid1ProcessFacts u.external ∧ LinuxUserProofs.VM.NoKvm u.external

/-- The ATTEST site's emission obligation, up to its named premises. -/
theorem attest_site_emission {MachineInv : KernelState → Prop}
    (census : AttestSiteSteps MachineInv) (phase : AttestReturnPhase MachineInv)
    (valid : AttestReturnValid MachineInv) (ioctlNsm : AttestIoctlNsmOk MachineInv)
    (cuts : AttestReturnCuts MachineInv) (refined : AttestReturnRefinement MachineInv)
    (fields : AttestReturnMachineFields MachineInv) : SiteEmission MachineInv .attest := by
  intro h s w d u es inv mi network turn site step emit
  obtain ⟨empty,c,call,number,draw⟩ := attest_emitting_calls census inv mi network turn site step emit
  have edge : AttestReturnEdge MachineInv h s w d u es c :=
    ⟨inv,mi,network,turn,site,step,emit,call,number,empty⟩
  have nsm : NSMRequestsOk installed (history (h ++ [⟨s,d,u,es⟩])) (rxAt installed (h ++ [⟨s,d,u,es⟩])) := by
    rcases number with n16 | n318
    · exact ioctlNsm edge n16
    · exact attest_draw_nsm_ok inv.endpoint.nsm call n318
        (congrArg Prod.fst (nsm_silent (e := ⟨s,d,u,es⟩) (draw n318)))
  obtain ⟨edgeFacts,quiet,process,kvm⟩ := fields edge
  obtain ⟨effect,plan⟩ := attest_return_effect (e := ⟨s,d,u,es⟩) inv call number empty (phase edge)
    (valid edge) nsm (cuts edge) (refined edge) edgeFacts quiet process kvm
  unfold GatePost
  rw [step]
  exact ⟨w,effect,Or.inl plan,fun _ => rfl⟩

end ProvableZdr.Gate.Proof
