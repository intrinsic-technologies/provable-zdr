import ProvableZdr.Gate.Proof.MachineProcs
import ProvableZdr.Gate.Contracts.Descriptors.Pid1
import ProvableZdr.Gate.Proof.Files.File7
import ProvableZdr.Gate.Proof.Files.SignalDequeue
import ProvableZdr.Gate.Proof.Invariant.TimerExternal
import ProvableZdr.Gate.Proof.NetworkPeer
import ProvableZdr.Gate.Proof.CrossTaskMachinePeerPages
import ProvableZdr.Gate.Contracts.Coverage.MachineFields
import ProvableZdr.Gate.Contracts.Coverage.IoctlPhase
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.Proof.Machine.Pid1Settled

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

namespace MachineSignals

private def Dying (tid : Tid) (s : KernelState) : Bool :=
  (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill) tid s

def NoTaskBlocksSigkill (s : KernelState) : Prop :=
  ∀ tid task, s.external.task? tid = some task → Signal.member task.blockedSignals Signal.SIGKILL = false

def ActiveSigkillQueuedDying (s : KernelState) : Prop :=
  ∀ tid task proc, s.external.task? tid = some task → s.external.process? tid.toProcessId = some proc →
    task.exitWork = none → proc.groupExit = none →
    ∀ info : Signal.Info, info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending →
      info.number = Signal.SIGKILL → Dying tid s = true

end MachineSignals

namespace Procs

end Procs

/-- The loader starts with empty filter chains and the measured program never installs one. -/
def Seccomp (s : KernelState) : Prop :=
  ∀ tid task, s.external.task? tid = some task → task.seccompFilters = []

structure Pid1Facts (s : KernelState) : Prop where
  pid1Quiet : Cleanup.Pid1SignalsQuiet s.external
  pid1Process : Pid1ProcessFacts s.external
  noKvm : VM.NoKvm s.external
  settled : Pid1SettledPhase s

/-- Kernel facts carried forward from boot, independently of the wire cursor. -/
structure MachineInv (s : KernelState) : Prop where
  sockets : OnlyVsockSockets s.external
  engineSockets : EngineSocketFree s
  timers : Timerfd.NoTimerfd s.external
  peerPages : peerPages s.external
  masks : MachineSignals.NoTaskBlocksSigkill s ∧ MachineSignals.ActiveSigkillQueuedDying s
  defaultActions : Files.defaultActions s.external
  procs : ∃ child : Option Tid, Procs.Facts s.external child
  fds : Pid1Fds s
  file7 : Files.File7 s.external
  pid1 : Pid1Facts s
  pid1Ctx : Coverage.Pid1Ctx s
  pid1Stack : Coverage.Pid1Stack s
  seccomp : Seccomp s
  childCalls : ChildCalls s
  childFds : ChildFds s
  ioctlPending : Coverage.IoctlPending s

end ProvableZdr.Gate.Proof
