import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.WriteMachineHistory
import ProvableZdr.Gate.Proof.WriteSiteAssembly
import ProvableZdr.Gate.Proof.SealCallerFrames
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames
import ProvableZdr.Gate.Contracts.Wire.SendOrigin

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser Contracts.Wire

/-- A PID-1 write at REP uses the reservation at the source cursor, including on a retry. -/
theorem scalar {h s w d u es c} (inv : Invariant installed h s w)
    (owner : siteAt h s = .reply) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (number : c.nr = 1) :
    DecisionCoverage h s w d (SendCall h w) := by
  have hist := nonempty_at_wire_site inv (by rw [owner]; decide)
  obtain ⟨_, _, _, _, _, _, _, _, pending⟩ := (inv.endpoint.refined.wire hist).sending
    d u es c (by simp [owner, Site.writes]) call pid number
  exact sendDecision_of_outcome step call pid number pending
    (pending_write_outcome inv step call pid number pending)

/-- The ordinary quiet effect supplies the original cursor and packet plan. -/
theorem silent {h s w d u es} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es) :
    DecisionCoverage h s w d (SendCall h w) := by
  have source := reached_machineInv inv
  have target := machineInv_step inv source step
  obtain ⟨effect, plan, nsm⟩ := effect_machine_fields inv source target step quiet
    (cut_arrival inv source target step quiet)
  exact .quiet step quiet.1 effect plan nsm

/-- The issue census retains REP's absolute sleep as well as the scalar write. -/
theorem emitting_call {h s w d u es} (inv : Invariant installed h s w)
    (net : NetworkDecision d = false) (turn : engineTurn s d = false)
    (site : gateSite h s d = .reply) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) :
    ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧ (c.nr = 1 ∨ c.nr = 230) := by
  have coverage : CallSetup.GateTransferCoverage := Coverage.gateTransferCoverage_local
  have kept : Receive.Pid1VisibleKept := @Receive.pid1VisibleKept_closed
  have live : Coverage.Pid1LiveFramesOwn := ZdrInstance.pid1LiveFramesOwn
  have aligned : Receive.Pid1RetAlignedOwn := ZdrInstance.pid1RetAlignedOwn
  have start : Receive.Pid1OnlyStartEntersMain :=
    Census.pid1OnlyStartEntersMain_of_coverage coverage kept @reached_machineInv
  have frames : SealCallerFrames := seal_caller_frames coverage @reached_machineInv kept live aligned
  have mi := reached_machineInv inv
  rcases writing_site_calls start live aligned @reached_machineInv kept frames h s w d u es
      inv mi net turn (by simp [site, Site.writes]) step emit with ⟨c, call, pid, kind⟩ | notify
  · exact ⟨c, call, pid, kind.imp_right And.right⟩
  · obtain ⟨_, procs⟩ := mi.procs
    have pending := notify.2.1
    rw [procs.noNotification] at pending
    cases pending

/-- Initial handler replies can arm the timer or record an immediate error. -/
def SleepReply : Prop :=
  ∀ {h s w answers u es c}, Invariant installed h s w → siteAt h s = .reply →
    Engine.step P s (.reply answers) = .next u es → Emitting h s (.reply answers) →
    (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 → c.nr = 230 →
    DecisionCoverage h s w (.reply answers) (SendCall h w)

/-- The later PID-1 resume consumes the saved release sleep. -/
def SleepResume : Prop :=
  ∀ {h s w answers u es c}, Invariant installed h s w → siteAt h s = .reply →
    Engine.step P s (.resume pid1 answers) = .next u es → Emitting h s (.resume pid1 answers) →
    (Edge.mk s (.resume pid1 answers) u es).call = some c → c.tid = pid1 → c.nr = 230 →
    DecisionCoverage h s w (.resume pid1 answers) (SendCall h w)

theorem coverage (reply : SleepReply) (resume : SleepResume)
    (h s w d) (inv : Invariant installed h s w)
    (net : NetworkDecision d = false) (turn : engineTurn s d = false)
    (site : gateSite h s d = .reply) : DecisionCoverage h s w d (SendCall h w) := by
  have safe := StepSafe.stopped (stepSafe (h := h) net turn) inv
  cases step : Engine.step P s d with
  | reject => exact .kernel (by simp [step])
  | gap g => exact .kernel (by simpa only [step] using safe)
  | brokenInvariant why => exact False.elim (by simpa only [step] using safe)
  | next u es =>
    by_cases quiet : NoEmission h s d u es
    · exact silent inv step quiet
    have emit : Emitting h s d := by simpa only [Emitting, step] using quiet
    have owner := gateSite_parent_of_ne_launch site (by decide)
    obtain ⟨c, call, pid, nr | nr⟩ := emitting_call inv net turn site step emit
    · exact scalar inv owner step call pid nr
    cases d with
    | reply a => exact reply inv owner step emit call pid nr
    | resume tid a =>
      obtain ⟨who, _⟩ := Contracts.Attempt.call_resume rfl call
      cases who.symm.trans pid
      exact resume inv owner step emit call pid nr
    | _ => cases call

end ProvableZdr.Gate.Proof.Sub.ReplySite
