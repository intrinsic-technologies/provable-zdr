import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFork
import ProvableZdr.Gate.Proof.Machine.Extra.ChildResumeDomain
import ProvableZdr.Gate.Proof.Machine.Extra.ChildNetwork
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupSchedule
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExitStage

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- A network event preserves the physical resume context, descriptor table
and user bytes at every pre-exec child's measured position. -/
theorem childSetup_network {s u : KernelState} {id event es}
    (old : ChildSetup s) (step : Engine.step P s (.network id event) = .next u es) : ChildSetup u := by
  intro t r other gate saved
  have peer := PeerView.network step t
  obtain ⟨j,table,pos⟩ := old t r other (peer.image ▸ gate) (peer.saved ▸ saved)
  exact ⟨j,peer.setupTable table,by
    simpa only [ArmPosition,ArmRegs.holds,InRegion,peer.bytes] using pos⟩

def ParentForkReply (s : KernelState) (d : Decision) : Prop :=
  ∃ answers, d = .reply answers ∧ ∃ call : KernelData.PendingSyscall s.external pid1,
    s.external.pendingSyscall? pid1 = some call ∧ Engine.syscallNumber call.entry.context = 57

/-- The pre-exec setup can be established directly on these transitions. -/
inductive DirectSetupStep (s : KernelState) : Decision → Prop where
  | fork {d} : ParentForkReply s d → DirectSetupStep s d
  | network (id event) : DirectSetupStep s (.network id event)
  | parked {d} : QuietParkedSwitch s d → DirectSetupStep s d
  | exitStage {tid task work answers} : tid ≠ pid1 → s.external.current = some tid →
      s.external.task? tid = some task → task.phase = .exiting work → DirectSetupStep s (.reply answers)
  | exitGroup {tid answers} (call : KernelData.PendingSyscall s.external tid) :
      tid ≠ pid1 → s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 231 →
      DirectSetupStep s (.reply answers)

/-- Fork, network, quiet parked-task switches and the child’s group exit follow their physical frames.
For the other decisions the reachable task bound identifies the last
walk row. Only a collecting PID-1 resume requires block-formation evidence. -/
theorem childSetup_step_cases {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : ChildSetup s) (source : PendingForkAt s)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (track : (¬ DirectSetupStep s d) → ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u)
    (fork_child_bytes : ∀ {answers tid args}, d = .reply answers →
      (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat (Tid.val tid))⟩ →
      1 < tid.val → ∀ a n, (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)) →
      ∀ j < n, taskByte u tid (a+j) = taskByte s pid1 (a+j))
    (waits : ∀ answers, d = .resume pid1 answers → CollectingWait4 h s u answers es) : ChildSetup u := by
  by_cases direct : DirectSetupStep s d
  · cases direct with
    | fork fork =>
      obtain ⟨answers,rfl,call,pending,number⟩ := fork
      exact childSetup_fork_reply inv mi target past machines source pending number step
        (fun seen lo => fork_child_bytes rfl seen lo)
    | network => exact childSetup_network old step
    | parked parked => exact parked.childSetup mi old step
    | exitStage other current found phase => exact childSetup_exit_stage mi other current found phase step
    | exitGroup call other pending nr => exact childSetup_exit_group mi other pending nr step
  · exact childSetup_of_bound (track direct) (TaskBound.step_collecting inv mi target waits step)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
