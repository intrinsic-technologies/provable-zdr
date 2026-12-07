import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ReplayStep
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Machine.Extra.BlockedOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ReceiveStop
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteStop
import ProvableZdr.Gate.Proof.Machine.Extra.SendStop
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt
import ProvableZdr.Gate.Proof.Machine.Extra.StartupReplies
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunProgress
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.Fields.Sockets
import ProvableZdr.Gate.Proof.Machine.Fields.EngineSockets
import ProvableZdr.Gate.Proof.Machine.Fields.Timers
import ProvableZdr.Gate.Proof.Machine.Fields.PeerPages
import ProvableZdr.Gate.Proof.Machine.Fields.Masks
import ProvableZdr.Gate.Proof.Machine.Fields.DefaultActions
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Proof.Machine.Fields.Fds.Steps
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Machine.Fields.File7.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Ctx
import ProvableZdr.Gate.Proof.Machine.Fields.IoctlPending
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Stack
import ProvableZdr.Gate.Proof.Machine.Fields.Seccomp
import ProvableZdr.Gate.Proof.Machine.Fields.ChildCallSteps
import ProvableZdr.Gate.Proof.Sub.ChildEngineCalls.FileReply
import ProvableZdr.Gate.Proof.Machine.Fields.ChildFds
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Quiet.RunSafe
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow
import ProvableZdr.Gate.Proof.Machine.Quiet.RestNetwork
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Machine.Quiet.RestKill
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RestAttempt
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Pipes
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecStdio
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Proof.Machine.PendingFork
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleSafe
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.Extra.ResumeSafe
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadFinish
import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReply
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.QuietCore
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkDescriptors
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Proof.Machine.QuietCount
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Machine.Quiet.UnixStreamWait
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherFileRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem boot {b s} (_ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : MachineInv s := by
  refine ⟨Fields.Sockets.boot loaded, Fields.EngineSockets.boot _ok loaded, Fields.Timers.boot loaded,
    Fields.PeerPages.boot loaded, Fields.Masks.boot loaded, Fields.DefaultActions.boot loaded,
    Fields.Procs.boot loaded, Fields.Fds.boot loaded, Fields.File7.boot _ok loaded,
    Fields.Pid1.boot loaded, Fields.Pid1Ctx.boot loaded, Fields.Pid1Stack.boot _ok loaded,
    Fields.Seccomp.boot loaded, Fields.ChildCalls.boot loaded, Fields.ChildFds.boot loaded,
    Coverage.IoctlPending.boot loaded⟩

namespace MachineInv

/-- Boot constructor exported under the machine-invariant namespace for skeleton assembly. -/
theorem boot {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : MachineInv s :=
  ProvableZdr.Gate.Proof.boot ok loaded

theorem sockets_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    OnlyVsockSockets u.external := by
  exact Fields.Sockets.step_run inv mi step

theorem sockets_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    OnlyVsockSockets u.external := by
  exact Fields.Sockets.step_resume inv mi step

theorem sockets_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    OnlyVsockSockets u.external := by
  exact Fields.Sockets.step_schedule inv mi step

theorem sockets_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    OnlyVsockSockets u.external := by
  exact Fields.Sockets.step_trigger inv mi step

theorem sockets_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    OnlyVsockSockets u.external := by
  exact Fields.Sockets.step_network inv mi step

theorem sockets_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    OnlyVsockSockets u.external := by
  exact Fields.Sockets.step_reapExternal inv mi step

theorem engineSockets_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    EngineSocketFree u := by
  exact Fields.EngineSockets.step_run inv mi step

theorem engineSockets_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s) (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    EngineSocketFree u := by
  exact Fields.EngineSockets.step_reply inv mi source step

theorem engineSockets_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    EngineSocketFree u := by
  exact Fields.EngineSockets.step_resume inv mi step

theorem engineSockets_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    EngineSocketFree u := by
  exact Fields.EngineSockets.step_schedule inv mi step

theorem engineSockets_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    EngineSocketFree u := by
  exact Fields.EngineSockets.step_trigger inv mi step

theorem engineSockets_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    EngineSocketFree u := by
  exact Fields.EngineSockets.step_network inv mi step

theorem engineSockets_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    EngineSocketFree u := by
  exact Fields.EngineSockets.step_reapExternal inv mi step

theorem timers_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Timerfd.NoTimerfd u.external := by
  exact Fields.Timers.step_run inv mi step

theorem timers_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Timerfd.NoTimerfd u.external := by
  exact Fields.Timers.step_reply inv mi step

theorem timers_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Timerfd.NoTimerfd u.external := by
  exact Fields.Timers.step_resume inv mi step

theorem timers_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Timerfd.NoTimerfd u.external := by
  exact Fields.Timers.step_schedule inv mi step

theorem timers_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Timerfd.NoTimerfd u.external := by
  exact Fields.Timers.step_trigger inv mi step

theorem timers_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Timerfd.NoTimerfd u.external := by
  exact Fields.Timers.step_network inv mi step

theorem timers_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Timerfd.NoTimerfd u.external := by
  exact Fields.Timers.step_reapExternal inv mi step

theorem peerPages_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  exact Fields.PeerPages.step_run inv mi step

theorem peerPages_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  exact Fields.PeerPages.step_resume inv mi step

theorem peerPages_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  exact Fields.PeerPages.step_schedule inv mi step

theorem peerPages_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  exact Fields.PeerPages.step_trigger inv mi step

theorem peerPages_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  exact Fields.PeerPages.step_network inv mi step

theorem peerPages_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ProvableZdr.Gate.Proof.peerPages u.external := by
  exact Fields.PeerPages.step_reapExternal inv mi step

theorem masks_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact Fields.Masks.step_run inv mi step

theorem masks_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact Fields.Masks.step_resume inv mi step

theorem masks_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact Fields.Masks.step_schedule inv mi step

theorem masks_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact Fields.Masks.step_trigger inv mi step

theorem masks_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact Fields.Masks.step_network inv mi step

theorem masks_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  exact Fields.Masks.step_reapExternal inv mi step

theorem defaultActions_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Files.defaultActions u.external := by
  exact Fields.DefaultActions.step_run inv mi step

theorem defaultActions_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Files.defaultActions u.external := by
  exact Fields.DefaultActions.step_reply inv mi step

theorem defaultActions_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Files.defaultActions u.external := by
  exact Fields.DefaultActions.step_resume inv mi step

theorem defaultActions_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Files.defaultActions u.external := by
  exact Fields.DefaultActions.step_schedule inv mi step

theorem defaultActions_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Files.defaultActions u.external := by
  exact Fields.DefaultActions.step_trigger inv mi step

theorem defaultActions_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Files.defaultActions u.external := by
  exact Fields.DefaultActions.step_network inv mi step

theorem defaultActions_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Files.defaultActions u.external := by
  exact Fields.DefaultActions.step_reapExternal inv mi step

theorem procs_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  exact Fields.Procs.step_reply inv mi step

theorem procs_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  exact Fields.Procs.step_resume inv mi step

theorem procs_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  exact Fields.Procs.step_schedule inv mi step

theorem procs_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  exact Fields.Procs.step_trigger inv mi step

theorem procs_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  exact Fields.Procs.step_network inv mi step

theorem procs_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  exact Fields.Procs.step_reapExternal inv mi step

theorem fds_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Pid1Fds u := by
  exact Fields.Fds.step_resume inv mi step

theorem fds_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Pid1Fds u := by
  exact Fields.Fds.step_schedule inv mi sites step

theorem fds_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Pid1Fds u := by
  exact Fields.Fds.step_trigger inv mi step

theorem fds_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Pid1Fds u := by
  exact Fields.Fds.step_network inv mi step

theorem fds_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Pid1Fds u := by
  exact Fields.Fds.step_reapExternal inv mi step

theorem file7_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Files.File7 u.external := by
  exact Fields.File7.step_schedule inv mi step

theorem file7_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Files.File7 u.external := by
  exact Fields.File7.step_trigger inv mi step

theorem file7_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Files.File7 u.external := by
  exact Fields.File7.step_network inv mi step

theorem file7_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Files.File7 u.external := by
  exact Fields.File7.step_reapExternal inv mi step

theorem pid1_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Pid1Facts u := by
  exact Fields.Pid1.step_run inv mi step

theorem pid1_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Pid1Facts u := by
  exact Fields.Pid1.step_reply inv mi step

theorem pid1_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Pid1Facts u := by
  exact Fields.Pid1.step_resume inv mi step

theorem pid1_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Pid1Facts u := by
  exact Fields.Pid1.step_schedule inv mi step

theorem pid1_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Pid1Facts u := by
  exact Fields.Pid1.step_trigger inv mi step

theorem pid1_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Pid1Facts u := by
  exact Fields.Pid1.step_network inv mi step

theorem pid1_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Pid1Facts u := by
  exact Fields.Pid1.step_reapExternal inv mi step

theorem pid1Ctx_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Coverage.Pid1Ctx u := by
  exact Fields.Pid1Ctx.step_reply inv mi step

theorem resume_send_source {s tid answers} (mi : MachineInv s) :
    Pid1Phase.ResumeSendSource (s := s) (tid := tid) (answers := answers) mi := by
  intro r prior e it es ran events step was changed installedWait self
  subst tid
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨g, m, task, entry0, wait0, pre, post, row, phase, resumed, trace⟩ :=
    Resume.resume_trace ready mi.sockets (facts.waits Spec.Gate.pid1) ran
  obtain ⟨new, found, blocked⟩ := installedWait
  have foundM : m.task? Spec.Gate.pid1 = some new := by
    simpa only [KernelData.task?, post.tasks] using found
  have prior_eq : prior = task := Option.some.inj (was.symm.trans row)
  subst prior
  have refs := Extra.KernelStop.retryTrace_references
    (pre.host ▸ mi.pid1.pid1Process.rootNamespace)
    (by
      obtain ⟨parent, hit, init, _, _⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (row.symm.trans hit)
      exact init)
    (facts.waits Spec.Gate.pid1 task entry0 wait0 row phase)
    trace foundM blocked
  have source : ∀ prev : SocketTransfer, wait0 ≠ .socket (.vsock (.send prev)) := by
    cases changed with
    | inl pending =>
      rw [pending] at phase
      cases phase
    | inr blocked =>
      obtain ⟨wait, phase', nonsend⟩ := blocked
      have eq : Task.Phase.blocked e wait = Task.Phase.blocked entry0 wait0 :=
        phase'.symm.trans phase
      cases eq
      exact nonsend
  have direction := refs.2 true
  cases wait0 with
  | socket socket =>
    cases socket with
    | vsock v =>
      cases v with
      | send prev => exact (source prev rfl).elim
      | _ => simp [Extra.KernelStop.transferFile?] at direction
  | _ => simp [Extra.KernelStop.transferFile?] at direction

theorem pid1Ctx_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Coverage.Pid1Ctx u := by
  exact Fields.Pid1Ctx.step_resume inv mi step (resume_send_source mi)

theorem pid1Ctx_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Coverage.Pid1Ctx u := by
  exact Fields.Pid1Ctx.step_schedule inv mi step

theorem pid1Ctx_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Coverage.Pid1Ctx u := by
  exact Fields.Pid1Ctx.step_trigger inv mi step

theorem pid1Ctx_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Coverage.Pid1Ctx u := by
  exact Fields.Pid1Ctx.step_network inv mi step

theorem pid1Ctx_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Coverage.Pid1Ctx u := by
  exact Fields.Pid1Ctx.step_reapExternal inv mi step

/-- REPLACES `Fields.Pid1Stack.step_run`: the PID-1 stack field across a run, from the source
tuple. Why true: `Pid1Stack u` asks for an existential history `g` with live, aligned frames at
`u` and the write-caller bound. Take `g := h ++ [e]` (this execution's history): its frames are
live at `u` by the stack component of the target record (`InvariantExtra.stack_step`, from the
source `LiveFrames ∧ StackSwitchR12`), aligned by the source `StackSwitchR12` and the measured
CALL/RET rows, and the write-caller bound at a measured write CALL is the independent stack
layout (`Coverage.OtherGatePushBounds`, `dispatcher_call_frame`). Historic pushes use the
archived machine state at the CALL (`src.past`, as `Coverage.live_slot_bounds` needs). The old
leaf's statement implies this one (`Checks/invariant-extra.lean`). -/
theorem Fields.Pid1Stack.step_run_of_source {h s w u es inputs} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.run inputs) = .next u es) :
    Coverage.Pid1Stack u :=
  Sub.Pid1Stack.step_run_of_source' inv src step

theorem pid1Stack_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Coverage.Pid1Stack u := by
  exact Fields.Pid1Stack.step_trigger inv mi step

theorem pid1Stack_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Coverage.Pid1Stack u := by
  exact Fields.Pid1Stack.step_network inv mi step

theorem pid1Stack_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Coverage.Pid1Stack u := by
  exact Fields.Pid1Stack.step_reapExternal inv mi step

theorem seccomp_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Seccomp u := by
  exact Fields.Seccomp.step_run inv mi step

theorem seccomp_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Seccomp u := by
  exact Fields.Seccomp.step_reply inv mi step

theorem seccomp_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Seccomp u := by
  exact Fields.Seccomp.step_resume inv mi step

theorem seccomp_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Seccomp u := by
  exact Fields.Seccomp.step_schedule inv mi step

theorem seccomp_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Seccomp u := by
  exact Fields.Seccomp.step_trigger inv mi step

theorem seccomp_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Seccomp u := by
  exact Fields.Seccomp.step_network inv mi step

theorem seccomp_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Seccomp u := by
  exact Fields.Seccomp.step_reapExternal inv mi step

theorem childCalls_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildCalls u := by
  exact Fields.ChildCalls.step_resume inv mi step

theorem childCalls_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildCalls u := by
  exact Fields.ChildCalls.step_schedule inv mi step

theorem childCalls_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    ChildCalls u := by
  exact Fields.ChildCalls.step_trigger inv mi step

theorem childCalls_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ChildCalls u := by
  exact Fields.ChildCalls.step_network inv mi step

theorem childCalls_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ChildCalls u := by
  exact Fields.ChildCalls.step_reapExternal inv mi step

theorem childFds_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ChildFds u := by
  exact Fields.ChildFds.step_run inv mi step

theorem childFds_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s) (source : Extra.ChildSource s)
    (backed : KernelFrame.AllEntriesBacked s.external)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildFds u := by
  exact Fields.ChildFds.step_reply inv mi source backed step

theorem childFds_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ChildFds u := by
  exact Fields.ChildFds.step_resume inv mi step

theorem childFds_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ChildFds u := by
  exact Fields.ChildFds.step_schedule inv mi step

theorem childFds_step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    ChildFds u := by
  exact Fields.ChildFds.step_trigger inv mi step

theorem childFds_step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ChildFds u := by
  exact Fields.ChildFds.step_network inv mi step

theorem childFds_step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ChildFds u := by
  exact Fields.ChildFds.step_reapExternal inv mi step

/-- The local machine step: every field of the target from the source tuple of this edge
(source invariant, `MachineInv`, `InvariantExtra` and the archive of the earlier edges). It is
the machine half of the single history induction; it calls no public wrapper that is itself a
projection of that induction. The engine half of `ChildCalls` at the target is a premise:
`step_local` takes it from the successor replay, and the file-effect proof takes it from the
source at the four file replies. -/
private theorem step_local_with_engine {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s d = .next u es)
    (permitted : ∀ c, (Edge.mk s d u es).call = some c → permittedCall installed ⟨s,d,u,es⟩ c)
    (engine : ChildEngineCalls u) :
    MachineInv u := by
  have mi := src.machine
  have past : CallSetup.PriorTransfers h := src.extra.transfers
  have table := src.extra.pid1Frames.2.2.2.2.1
  have ctx := Census.ctx_step_direct inv mi past table
    (fun {tid answers} => resume_send_source (tid := tid) (answers := answers) mi) accepted
  have ioctl : Coverage.IoctlPending u := Fields.IoctlPending.step inv mi ctx accepted
  cases d with
  | run inputs =>
    exact ⟨sockets_step_run inv mi accepted,
      engineSockets_step_run inv mi accepted,
      timers_step_run inv mi accepted,
      peerPages_step_run inv mi accepted,
      masks_step_run inv mi accepted,
      defaultActions_step_run inv mi accepted,
      Fields.Procs.step_run_of_prior (InvariantExtra.forkClear_of_source inv src) inv mi past table accepted,
      Pid1Fds.of_halves (Pid1Cases.slots_step_run mi accepted)
        (Sub.Pid1Table.calls_step_run_of_history_src Boot.heartbeatWriteSource inv src
          (Sub.Pid1OpenSites.siteFacts inv src) accepted),
      Fields.File7.step_run_of_source inv src accepted,
      pid1_step_run inv mi accepted,
      ctx,
      Fields.Pid1Stack.step_run_of_source inv src accepted,
      seccomp_step_run inv mi accepted,
      Fields.ChildCalls.step_run_of_engine inv src accepted engine,
      childFds_step_run inv mi accepted, ioctl⟩
  | reply answers =>
    exact ⟨SocketReply.reply_protocols mi.defaultActions mi.seccomp permitted mi.sockets accepted,
      engineSockets_step_reply inv mi (src.child inv) accepted,
      timers_step_reply inv mi accepted,
      Fields.PeerPages.step_reply_of_source src accepted,
      Fields.Masks.step_reply_of_permitted inv mi permitted accepted,
      defaultActions_step_reply inv mi accepted,
      procs_step_reply inv mi accepted,
      Fields.Fds.step_reply_of_calls inv mi (Sub.Pid1OpenSites.siteFacts inv src) (src.child inv)
        (Sub.KfFields.calls_reply_of_history inv mi src.prefixMachine accepted) accepted,
      Fields.File7.step_reply_of_source inv src accepted,
      pid1_step_reply inv mi accepted,
      ctx,
      Sub.Pid1Stack.step_reply_of_source inv src src.extra.pid1Frames
        (fun split => (src.past split).1.2.pid1Frames) accepted,
      seccomp_step_reply inv mi accepted,
      Fields.ChildCalls.step_reply_of_engine inv mi (src.child inv) accepted engine,
      childFds_step_reply inv mi (src.child inv) (KernelFrame.all_entries_backed inv src) accepted, ioctl⟩
  | resume tid answers =>
    exact ⟨sockets_step_resume inv mi accepted,
      engineSockets_step_resume inv mi accepted,
      timers_step_resume inv mi accepted,
      peerPages_step_resume inv mi accepted,
      masks_step_resume inv mi accepted,
      defaultActions_step_resume inv mi accepted,
      procs_step_resume inv mi accepted,
      fds_step_resume inv mi accepted,
      Fields.File7.step_resume_of_source inv src accepted,
      pid1_step_resume inv mi accepted,
      ctx,
      Sub.Pid1Stack.step_resume_of_source inv src src.extra.pid1Frames
        (fun split => (src.past split).1.2.pid1Frames) accepted,
      seccomp_step_resume inv mi accepted,
      childCalls_step_resume inv mi accepted,
      childFds_step_resume inv mi accepted, ioctl⟩
  | schedule tid =>
    exact ⟨sockets_step_schedule inv mi accepted,
      engineSockets_step_schedule inv mi accepted,
      timers_step_schedule inv mi accepted,
      peerPages_step_schedule inv mi accepted,
      masks_step_schedule inv mi accepted,
      defaultActions_step_schedule inv mi accepted,
      procs_step_schedule inv mi accepted,
      fds_step_schedule inv mi (Sub.Pid1OpenSites.siteFacts inv src) accepted,
      file7_step_schedule inv mi accepted,
      pid1_step_schedule inv mi accepted,
      ctx,
      Sub.Pid1Stack.step_schedule_of_source inv src src.extra.pid1Frames accepted,
      seccomp_step_schedule inv mi accepted,
      childCalls_step_schedule inv mi accepted,
      childFds_step_schedule inv mi accepted, ioctl⟩
  | trigger id answers =>
    exact ⟨sockets_step_trigger inv mi accepted,
      engineSockets_step_trigger inv mi accepted,
      timers_step_trigger inv mi accepted,
      peerPages_step_trigger inv mi accepted,
      masks_step_trigger inv mi accepted,
      defaultActions_step_trigger inv mi accepted,
      procs_step_trigger inv mi accepted,
      fds_step_trigger inv mi accepted,
      file7_step_trigger inv mi accepted,
      pid1_step_trigger inv mi accepted,
      ctx,
      pid1Stack_step_trigger inv mi accepted,
      seccomp_step_trigger inv mi accepted,
      childCalls_step_trigger inv mi accepted,
      childFds_step_trigger inv mi accepted, ioctl⟩
  | network id event =>
    exact ⟨sockets_step_network inv mi accepted,
      engineSockets_step_network inv mi accepted,
      timers_step_network inv mi accepted,
      peerPages_step_network inv mi accepted,
      masks_step_network inv mi accepted,
      defaultActions_step_network inv mi accepted,
      procs_step_network inv mi accepted,
      fds_step_network inv mi accepted,
      file7_step_network inv mi accepted,
      pid1_step_network inv mi accepted,
      ctx,
      pid1Stack_step_network inv mi accepted,
      seccomp_step_network inv mi accepted,
      childCalls_step_network inv mi accepted,
      childFds_step_network inv mi accepted, ioctl⟩
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    exact ⟨sockets_step_reapExternal inv mi accepted,
      engineSockets_step_reapExternal inv mi accepted,
      timers_step_reapExternal inv mi accepted,
      peerPages_step_reapExternal inv mi accepted,
      masks_step_reapExternal inv mi accepted,
      defaultActions_step_reapExternal inv mi accepted,
      procs_step_reapExternal inv mi accepted,
      fds_step_reapExternal inv mi accepted,
      file7_step_reapExternal inv mi accepted,
      pid1_step_reapExternal inv mi accepted,
      ctx,
      pid1Stack_step_reapExternal inv mi accepted,
      seccomp_step_reapExternal inv mi accepted,
      childCalls_step_reapExternal inv mi accepted,
      childFds_step_reapExternal inv mi accepted, ioctl⟩

/-- The engine half of `ChildCalls` at the target comes from the successor replay and the
pending-call clause of the engine's prefix theorem, for every decision. -/
theorem step_local {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s d = .next u es) (edge : EdgeFactsBefore installed ⟨s, d, u, es⟩) :
    MachineInv u :=
  step_local_with_engine inv src accepted edge.permitted
    ((InvariantExtra.replay_step inv src accepted edge).childEngineCallsOfSafe Engine.prefixConfined)

end MachineInv

private theorem offsiteWrites {h s w} (inv : Invariant installed h s w)
    (source : SourceFacts h s) : CallPolicy.ReplyWriteAt s :=
  Sub.ChildSetup.ReplyOther.writesAt inv source

/-- Model-writer replies supply the remaining four catalog rows for the file effect. The proof
needs the target machine only at the four file replies, where the engine half of `ChildCalls`
comes from the source (`ChildEntry.fileReplyCalls`), before the successor replay exists. -/
theorem effect_edge_files_of_writers (mw : Pid1Entries.ModelWriterReplies) {h s w d u es}
    (invariant : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es) :
    OnlyModelFile ⟨s,d,u,es⟩ := by
  have permitted := permitted_of_sources invariant source.extra.replay source.machine
    (MachineInv.callSites invariant source.machine) (offsiteWrites invariant source)
    (fun _ _ _ => source.extra.stop.sockets.1) step
  apply Sub.ChildAssembly.effect_edge_files_of_reply_targets Sub.CatalogFrames.catalogHandlerFrames
    (Sub.ChildAssembly.fileRowReplies_of_modelWriter mw) invariant source
    _ step permitted
    (Quiet.sealed_source_final Sub.CatalogFrames.catalogHandlerFrames Quiet.Handlers.sealedFileRows
      invariant source)
  intro answers tid call decision pending number
  subst d
  exact MachineInv.step_local_with_engine invariant source step permitted
    (ChildEntry.fileReplyCalls invariant source.machine (source.child invariant) call pending number step)

open Pid1Entries.FsContexts in
/-- The catalog rows preserving PID 1's umask suffice for the file effect of an accepted edge. -/
theorem effect_edge_files_of_catalog (rows : RawRows DefaultMask catalogRows) {h s w d u es}
    (invariant : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es) : OnlyModelFile ⟨s,d,u,es⟩ :=
  effect_edge_files_of_writers (Pid1Entries.modelWriterReplies_of_catalog rows) invariant source step

/- The source half of the edge facts, from the source tuple of the edge. Keeping each projection
   named lets its owner replace only the corresponding obligation. -/
theorem effect_edge_files {h s w d u es}
    (invariant : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es) :
    OnlyModelFile ⟨s,d,u,es⟩ := by
  exact effect_edge_files_of_catalog Pid1Entries.FsContexts.catalog_rawRows invariant source step

theorem effect_edge_before {h s w d u es}
    (invariant : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es) :
    EngineSocketFree s := by
  exact source.machine.engineSockets

theorem effect_edge_permitted {h s w d u es}
    (invariant : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es) :
    ∀ c, (Edge.mk s d u es).call = some c →
      permittedCall installed ⟨s,d,u,es⟩ c := by
  exact permitted_of_sources invariant source.extra.replay source.machine
    (MachineInv.callSites invariant source.machine) (offsiteWrites invariant source)
    (fun _ _ _ => source.extra.stop.sockets.1) step

theorem effect_edge_tty {h s w d u es}
    (invariant : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es) :
    ∀ t, ttyWritten s u t = [] :=
  Quiet.tty_of_permitted
    (Quiet.ttyOutputFrame_of_handlers Sub.CatalogFrames.catalogHandlerFrames) step
    (effect_edge_permitted invariant source step)

theorem effect_edge_exec {h s w d u es}
    (invariant : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es) :
    ExecStdio ⟨s,d,u,es⟩ := by
  exact Extra.ChildTrack.exec_stdio_of_source source step

/-- The five edge facts that read only the source, built before the target `MachineInv`. -/
theorem edgeFactsBefore {h s w d u es}
    (invariant : Invariant installed h s w) (source : SourceFacts h s)
    (step : Engine.step P s d = .next u es) :
    EdgeFactsBefore installed ⟨s,d,u,es⟩ :=
  ⟨effect_edge_files invariant source step,
    effect_edge_before invariant source step,
    effect_edge_tty invariant source step,
    effect_edge_permitted invariant source step,
    effect_edge_exec invariant source step⟩

/-- The local step of the single history induction (`History.StepAt Held`): the source half of
the edge facts, the target `MachineInv` from the local machine step, then the target
`InvariantExtra` from the source tuple and that target. -/
theorem Held.step {h e} (held : Held h e.before) (past : History.EarlierAt Held h) :
    History.StepAt Held h e := by
  obtain ⟨s, d, u, es⟩ := e
  intro w inv accepted
  have src : SourceFacts h s := ⟨held.1, held.2, past⟩
  have edge := edgeFactsBefore inv src accepted
  have target := MachineInv.step_local inv src accepted edge
  exact ⟨target, InvariantExtra.step inv src target accepted edge⟩

theorem Held.boot {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : Held [] s :=
  ⟨MachineInv.boot ok loaded, InvariantExtra.boot ok loaded⟩

/-- The single history induction along an invariant's archive: the carried facts at the
invariant's state and the archive of every earlier edge. -/
theorem Invariant.sourceFacts {h s w} (inv : Invariant installed h s w) : SourceFacts h s :=
  let r := History.historyOfInvariant Held.boot (fun held past => Held.step held past) inv
  ⟨r.1.1, r.1.2, r.2⟩

namespace Extra.KernelStop

end Extra.KernelStop

/-- The engine half of `ChildCalls` at the target of an accepted step: the successor replay and
the pending-call clause of the engine's prefix theorem. A projection of the history induction,
for use after it. -/
theorem Fields.ChildCalls.childEngineCalls {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) : ChildEngineCalls u :=
  have src : SourceFacts h s := ⟨mi, inv.sourceFacts.extra, inv.sourceFacts.past⟩
  (InvariantExtra.replay_step inv src step (edgeFactsBefore inv src step)).childEngineCallsOfSafe
    Engine.prefixConfined

theorem Fields.ChildCalls.step_run_of_source {h s w u es inputs} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ChildCalls u :=
  Fields.ChildCalls.step_run_of_engine inv src step (Fields.ChildCalls.childEngineCalls inv src.machine step)

theorem Fields.ChildCalls.step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (source : Extra.ChildSource s) (step : Engine.step P s (.reply answers) = .next u es) : ChildCalls u :=
  Fields.ChildCalls.step_reply_of_engine inv mi source step (Fields.ChildCalls.childEngineCalls inv mi step)

theorem MachineInv.childCalls_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s) (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildCalls u := by
  exact Fields.ChildCalls.step_reply inv mi source step

theorem MachineInv.childCalls_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ChildCalls u := by
  exact Fields.ChildCalls.step_run_of_source inv inv.sourceFacts step

namespace CallPolicy

end CallPolicy

theorem permitted_of_replay_valid {h s w d u es} (inv : Invariant installed h s w)
    (replay : Extra.EngineReplay h s)
    (mi : MachineInv s) (callSites : Coverage.Pid1CallSites s)
    (valid : ∀ tid answers, d = .resume tid answers → s.external.socketWaitsValid = true)
    (step : Engine.step P s d = .next u es) :
    ∀ c, (Edge.mk s d u es).call = some c → permittedCall installed ⟨s,d,u,es⟩ c :=
  permitted_of_sources inv replay mi callSites (offsiteWrites inv inv.sourceFacts) valid step

/-- Replies use replay at the source without consulting any retained retry wait. -/
theorem permitted_reply_of_replay {h s w answers u es} (inv : Invariant installed h s w)
    (replay : Extra.EngineReplay h s) (mi : MachineInv s) (sites : Coverage.Pid1CallSites s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s,.reply answers,u,es⟩ c :=
  permitted_of_replay_valid inv replay mi sites (fun _ _ eq => nomatch eq) step

/-- Run leaf of the call-site half: PID 1's arrival at a `write`, at the NSM `ioctl` and at the
`fork` call with the descriptors those positions hold, and any other instruction's frame. -/
theorem Pid1Cases.calls_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) : Pid1CallFds u :=
  Sub.Pid1Table.calls_step_run_of_history_src Boot.heartbeatWriteSource inv inv.sourceFacts sites step

theorem Pid1Cases.fds_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) : Pid1Fds u :=
  .of_halves (Pid1Cases.slots_step_run mi step) (Pid1Cases.calls_step_run inv mi sites step)

theorem Fields.Fds.step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Pid1Fds u :=
  Pid1Cases.fds_step_run inv mi sites step

theorem MachineInv.fds_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Pid1Fds u := by
  exact Fields.Fds.step_run inv mi sites step

theorem Pid1Cases.calls_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1CallFds u :=
  Sub.KfFields.calls_reply_of_history inv mi inv.sourceFacts.prefixMachine step

theorem Fields.Fds.step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (source : Extra.ChildSource s) (step : Engine.step P s (.reply answers) = .next u es) :
    Pid1Fds u :=
  Fields.Fds.step_reply_of_calls inv mi sites source (Pid1Cases.calls_step_reply inv mi step) step

theorem MachineInv.fds_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s) (source : Extra.ChildSource s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Pid1Fds u := by
  exact Fields.Fds.step_reply inv mi sites source step

theorem Fields.File7.step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Files.File7 u.external :=
  Fields.File7.step_run_of_source inv inv.sourceFacts step

theorem MachineInv.file7_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Files.File7 u.external := by
  exact Fields.File7.step_run inv mi step

/-- The child source facts at an invariant state (projection of the induction). -/
theorem Invariant.childSource {h s w} (inv : Invariant installed h s w) : Extra.ChildSource s :=
  inv.sourceFacts.child inv

/-- The history-indexed record at an invariant state (projection of the induction). -/
theorem Invariant.extra {h s w} (inv : Invariant installed h s w) : InvariantExtra h s :=
  inv.sourceFacts.extra

private theorem machine_transfers {h s w} (inv : Invariant installed h s w) :
    MachineInv s ∧ CallSetup.PriorTransfers h ∧ (∀ e ∈ h, MachineInv e.before) :=
  ⟨inv.sourceFacts.machine, inv.sourceFacts.extra.transfers, inv.sourceFacts.prefixMachine⟩

theorem Fields.PeerPages.step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : peerPages u.external :=
  Fields.PeerPages.step_reply_of_source inv.sourceFacts step

theorem MachineInv.peerPages_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : ProvableZdr.Gate.Proof.peerPages u.external :=
  Fields.PeerPages.step_reply inv mi step

theorem Fields.Sockets.step_reply_of_replay {h s w u es answers} (inv : Invariant installed h s w)
    (replay : Extra.EngineReplay h s) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    OnlyVsockSockets u.external := by
  exact SocketReply.reply_protocols mi.defaultActions mi.seccomp
    (permitted_reply_of_replay inv replay mi (MachineInv.callSites inv mi) step) mi.sockets step

theorem Fields.Masks.step_reply_of_replay {h s w u es answers} (inv : Invariant installed h s w)
    (replay : Extra.EngineReplay h s) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u :=
  Fields.Masks.step_reply_of_permitted inv mi
    (permitted_reply_of_replay inv replay mi (MachineInv.callSites inv mi) step) step

theorem Fields.Sockets.step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : OnlyVsockSockets u.external :=
  Fields.Sockets.step_reply_of_replay inv inv.extra.replay mi step

theorem Fields.Masks.step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u :=
  Fields.Masks.step_reply_of_replay inv inv.extra.replay mi step

theorem MachineInv.sockets_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : OnlyVsockSockets u.external :=
  Fields.Sockets.step_reply inv mi step

theorem MachineInv.masks_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u :=
  Fields.Masks.step_reply inv mi step

/-- The machine invariant at the source of each edge of the current history. -/
theorem Invariant.prefixMachineInv {h s w} (inv : Invariant installed h s w) :
    ∀ e ∈ h, MachineInv e.before := (machine_transfers inv).2.2

/-- All earlier edges carry their transfer classification and share this state's machine history. -/
theorem Pid1Phase.prior_transfers {h s w} (inv : Invariant installed h s w) :
    CallSetup.PriorTransfers h := (machine_transfers inv).2.1

/-- `GateTransferCoverage` as a projection of the single history induction: each edge's
classification from its source tuple (`Census.selectedRunTransfer_local` on the carried
`transfers` and the archived machine facts), with no `Pid1Phase.run_census`. -/
theorem Coverage.gateTransferCoverage_local : CallSetup.GateTransferCoverage := by
  intro h w e target inv step live noNetwork noTrigger lo hi arrived
  have src := inv.sourceFacts
  exact Coverage.transferAt_of_run inv src.machine
    (fun decision selected live lo hi arrived =>
      Census.selectedRunTransfer_local Coverage.retTransfer_of_machineStack
        Receive.pid1VisibleKept_closed inv src.machine src.prefixMachine step src.extra.transfers
        decision selected live lo hi arrived) step live noNetwork noTrigger lo hi arrived

theorem Fields.Procs.step_run {h s w u es inputs}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child :=
  Fields.Procs.step_run_of_prior (InvariantExtra.forkClear_of_source inv inv.sourceFacts) inv mi
    (Pid1Phase.prior_transfers inv) inv.sourceFacts.extra.pid1Frames.2.2.2.2.1 step

theorem MachineInv.procs_step_run {h s w u es inputs}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  exact Fields.Procs.step_run inv mi step

theorem MachineInv.pid1Stack_step_run {h s w u es inputs} (inv : Invariant installed h s w)
    (_mi : MachineInv s) (step : Engine.step P s (.run inputs) = .next u es) :
    Coverage.Pid1Stack u :=
  Fields.Pid1Stack.step_run_of_source inv inv.sourceFacts step

theorem MachineInv.pid1Stack_step_reply {h s w u es answers} (inv : Invariant installed h s w)
    (_mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es) :
    Coverage.Pid1Stack u :=
  Sub.Pid1Stack.step_reply_of_source inv inv.sourceFacts inv.sourceFacts.extra.pid1Frames
    (fun split => (inv.sourceFacts.past split).1.2.pid1Frames) step

theorem MachineInv.pid1Stack_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (_mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    Coverage.Pid1Stack u :=
  Sub.Pid1Stack.step_resume_of_source inv inv.sourceFacts inv.sourceFacts.extra.pid1Frames
    (fun split => (inv.sourceFacts.past split).1.2.pid1Frames) step

theorem MachineInv.pid1Stack_step_schedule {h s w u es tid} (inv : Invariant installed h s w)
    (_mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es) :
    Coverage.Pid1Stack u :=
  Sub.Pid1Stack.step_schedule_of_source inv inv.sourceFacts inv.sourceFacts.extra.pid1Frames step

theorem Fields.Pid1Ctx.step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Coverage.Pid1Ctx u := by
  exact Census.run_ctx_direct inv mi (Pid1Phase.prior_transfers inv)
    inv.sourceFacts.extra.pid1Frames.2.2.2.2.1 step

theorem MachineInv.pid1Ctx_step_run {h s w u es inputs} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Coverage.Pid1Ctx u := by
  exact Fields.Pid1Ctx.step_run inv mi step

/-- Public field step, a projection of the local step at the invariant's own source tuple. -/
theorem MachineInv.step {h s w d u es} (inv : Invariant installed h s w) (_mi : MachineInv s)
    (accepted : Engine.step P s d = .next u es) : MachineInv u :=
  MachineInv.step_local inv inv.sourceFacts accepted (edgeFactsBefore inv inv.sourceFacts accepted)

theorem machineInv_step {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es) : MachineInv u :=
  MachineInv.step inv mi step

theorem reached_machineInv {h s w} (inv : Invariant installed h s w) : MachineInv s :=
  (machine_transfers inv).1

theorem Invariant.machineInv {h s w} (inv : Invariant installed h s w) : MachineInv s :=
  reached_machineInv inv

/- The target half of the edge facts and their assembly. The source half is `edgeFactsBefore`. -/
theorem effect_edge_after {h s w d u es}
    (invariant : Invariant installed h s w) (source : MachineInv s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    EngineSocketFree u := by
  exact target.engineSockets

theorem effect_edge_facts {h s w d u es}
    (invariant : Invariant installed h s w) (source : MachineInv s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    EdgeFacts installed ⟨s,d,u,es⟩ :=
  (edgeFactsBefore invariant invariant.sourceFacts step).complete
    (effect_edge_after invariant source target step)

end ProvableZdr.Gate.Proof
