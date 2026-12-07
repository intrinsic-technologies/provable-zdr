import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Defs

/-!
# Top-level skeleton for `Spec.Gate.zdr`

`ZdrObligations` lists every obligation of the field-major proof as one
field (docs/gate/zdr-proof.md). `zdr_of_obligations` derives the frozen
release statement from them; it uses no `sorry`, so its axioms are only the
standard three. `Skeleton/ZdrInstance.lean` fills each field from the
current lemmas and audits the result's `sorry` leaves and axioms.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection

/-- One `MachineInv` field carried across an accepted step. -/
def FieldStep (F : KernelState → Prop) : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
    Engine.step P s d = .next u es → F u

/-- The successor contract of a quiet (non-emitting) accepted edge. -/
def QuietEffect : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → MachineInv u →
    Engine.step P s d = .next u es → NoEmission h s d u es → CutArrival h s d u es w →
    Effect installed h w ⟨s,d,u,es⟩ w ∧
      planned installed (h ++ [⟨s,d,u,es⟩]) w = planned installed h w ∧
      (installed.nsm.observe ⟨s,d,u,es⟩).1 = []

structure ZdrObligations : Prop where
  /-- Boot: QEMU reaches the first instruction and the initial invariants hold. -/
  productive : ProductiveBoot installed gateElf
  bootInv : ∀ b s, BootOk installed gateElf b → sBoot installed gateElf b = some s →
    Invariant installed [] s {}
  bootMachine : ∀ b s, BootOk installed gateElf b → sBoot installed gateElf b = some s →
    MachineInv s
  /-- The fifteen `MachineInv` fields, each across every accepted step. -/
  sockets : FieldStep fun u => OnlyVsockSockets u.external
  engineSockets : FieldStep fun u => EngineSocketFree u
  timers : FieldStep fun u => Timerfd.NoTimerfd u.external
  peerPages : FieldStep fun u => peerPages u.external
  masks : FieldStep fun u =>
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u
  defaultActions : FieldStep fun u => Files.defaultActions u.external
  procs : FieldStep fun u => ∃ child : Option Tid, Procs.Facts u.external child
  fds : FieldStep fun u => Pid1Fds u
  file7 : FieldStep fun u => Files.File7 u.external
  pid1 : FieldStep fun u => Pid1Facts u
  pid1Ctx : FieldStep fun u => Coverage.Pid1Ctx u
  pid1Stack : FieldStep fun u => Coverage.Pid1Stack u
  seccomp : FieldStep fun u => Seccomp u
  childCalls : FieldStep fun u => ChildCalls u
  childFds : FieldStep fun u => ChildFds u
  /-- Shared quiet-edge obligations (SiteCase.lean). -/
  stepSafe : ∀ {h s d}, NetworkDecision d = false → engineTurn s d = false → StepSafe h s d
  cutArrival : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → MachineInv u →
    Engine.step P s d = .next u es → NoEmission h s d u es → CutArrival h s d u es w
  quietEffect : QuietEffect
  /-- The fourteen gate sites, each only for its emitting successors. -/
  siteBoot : SiteEmission MachineInv .boot
  siteReadFrame : SiteEmission MachineInv .readFrame
  siteAttest : SiteEmission MachineInv .attest
  siteDocument : SiteEmission MachineInv .document
  siteLoad : SiteEmission MachineInv .load
  siteWeights : SiteEmission MachineInv .weights
  siteReady : SiteEmission MachineInv .ready
  siteRequest : SiteEmission MachineInv .request
  siteFinish : SiteEmission MachineInv .finish
  siteLaunch : SiteEmission MachineInv .launch
  siteDeadlines : SiteEmission MachineInv .deadlines
  siteReply : SiteEmission MachineInv .reply
  siteFail : SiteEmission MachineInv .fail
  siteCleanup : SiteEmission MachineInv .cleanup
  /-- Decisions outside the gate's own turns. -/
  network : ∀ {h s w} id event, Invariant installed h s w → MachineInv s →
    Post installed h s w (.network id event)
  engine : ∀ {h s w d}, Invariant installed h s w → MachineInv s → engineTurn s d = true →
    Post installed h s w d
  ioctlPending : FieldStep fun u => Coverage.IoctlPending u

namespace ZdrObligations
variable (o : ZdrObligations)
include o

theorem machineStep {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) : MachineInv u :=
  ⟨o.sockets inv mi step, o.engineSockets inv mi step, o.timers inv mi step,
    o.peerPages inv mi step, o.masks inv mi step, o.defaultActions inv mi step,
    o.procs inv mi step, o.fds inv mi step, o.file7 inv mi step, o.pid1 inv mi step,
    o.pid1Ctx inv mi step, o.pid1Stack inv mi step, o.seccomp inv mi step,
    o.childCalls inv mi step, o.childFds inv mi step, o.ioctlPending inv mi step⟩

theorem siteEmission : ∀ site, SiteEmission MachineInv site
  | .boot => o.siteBoot
  | .readFrame => o.siteReadFrame
  | .attest => o.siteAttest
  | .document => o.siteDocument
  | .load => o.siteLoad
  | .weights => o.siteWeights
  | .ready => o.siteReady
  | .request => o.siteRequest
  | .finish => o.siteFinish
  | .launch => o.siteLaunch
  | .deadlines => o.siteDeadlines
  | .reply => o.siteReply
  | .fail => o.siteFail
  | .cleanup => o.siteCleanup

theorem gateCase (site : Site) : MachineGateCase MachineInv site :=
  siteCase o.stepSafe o.machineStep o.cutArrival o.quietEffect site (o.siteEmission site)

theorem gateStep {h s w d} (inv : Invariant installed h s w) (mi : MachineInv s)
    (net : NetworkDecision d = false) (gate : engineTurn s d = false) :
    Post installed h s w d := by
  have con := o.gateCase (gateSite h s d) h s w d inv mi net gate rfl
  unfold GatePost at con
  unfold Post
  cases step : Engine.step P s d <;> rw [step] at con
  all_goals first | exact con | exact ⟨con.choose, con.choose_spec.1⟩

/-- Joint preservation of `Invariant` and `MachineInv` over every decision. -/
theorem preserves {h s w} (inv : Invariant installed h s w) (mi : MachineInv s) (d : Decision) :
    Post installed h s w d := by
  by_cases net : NetworkDecision d = true
  · cases d <;> try contradiction
    case network id event => exact o.network id event inv mi
  · cases eng : engineTurn s d with
    | false => exact o.gateStep inv mi (Bool.eq_false_iff.mpr net) eng
    | true => exact o.engine inv mi eng

theorem trace_safe (ds : List Decision) {h s w} (inv : Invariant installed h s w)
    (mi : MachineInv s) :
    Confidential installed ⟨h ++ (trace s ds).edges, (trace s ds).gap⟩ := by
  induction ds generalizing h s w with
  | nil =>
    simpa only [trace, List.append_nil] using inv.confidential none (by simp)
  | cons d rest ih =>
    have progress := o.preserves inv mi d
    unfold Post at progress
    cases hs : Engine.step P s d with
    | reject => simpa [trace, hs] using inv.confidential none (by simp)
    | gap g =>
      rw [hs] at progress
      simpa [trace, hs] using inv.confidential (some g) (by rintro _ ⟨⟩; exact progress)
    | brokenInvariant why => rw [hs] at progress; exact progress.elim
    | next u es =>
      rw [hs] at progress
      obtain ⟨v, effect⟩ := progress
      simpa only [trace, hs, List.append_assoc, List.singleton_append] using
        ih (inv.extend hs effect) (o.machineStep inv mi hs)

end ZdrObligations

/-- The release confidentiality statement, from the skeleton obligations alone. -/
theorem zdr_of_obligations (o : ZdrObligations) : Spec.Gate.zdr := by
  refine ⟨installed, installed_eq, o.productive, ?_⟩
  intro b ok
  obtain ⟨s, boot⟩ := Option.isSome_iff_exists.mp ok.1
  refine ⟨s, boot, fun ds => ?_⟩
  simpa using o.trace_safe ds (o.bootInv b s ok boot) (o.bootMachine b s ok boot)

end ProvableZdr.Gate.Proof
