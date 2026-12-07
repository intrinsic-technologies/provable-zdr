import ProvableZdr.Gate.Proof.Sub.ChildExec.LoaderDeathPath
import ProvableZdr.Gate.Proof.Sub.ChildExec.StatusLive
import ProvableZdr.Gate.Proof.Sub.ChildExec.MarkerWriter
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildOutcome
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ChildWriteFd
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipeGrowth
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalFork
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalReadEmpty
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalReporter
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalResume
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWriter
import ProvableZdr.Gate.Proof.Sub.KfChild.ReadPositive
import ProvableZdr.Gate.Proof.Sub.MTruncate.RoutedWired
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.FaithfulReach

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Contracts.Attempt
open Sub.PhaseWindows

/-- An empty status or output pipe first becomes nonempty on an attributed write, whether
the first byte is placed by the initial call or by a retry. -/
theorem gatePipeGrowth (safe : Llama2c.PrefixConfined engineElf) : KfSigkill.GatePipeGrowth := by
  intro h w e inv _ step id empty filled
  obtain ⟨byte, present⟩ := List.exists_mem_of_ne_nil _ filled
  exact childPipeGrowth safe e inv step id byte (by simp [empty]) present

/-- Wait arguments, wait completion, process lifetime, positive reads and pipe-fill
attribution at the recorded fork. The remaining exit-window and queue hypotheses refer to
the same child's reporter and to PID 1's status reader. -/
theorem childOutcome_at_fork (safe : Llama2c.PrefixConfined engineElf)
    (reached : ∀ {h s}, Reached installed h s → ∃ w, Invariant installed h s w)
    (voluntary : NoVoluntaryExits) (noTrap : KfSigkill.PreExecNoTrap)
    (path : KfSigkill.PreExecExecPath) (writer : KfSigkill.ChildWriteReader)
    (fills : WriteFills) (drain : PipeDrain) (readers : StatusReaders) (held : StatusHeld) :
    ChildOutcome installed := by
  have growth : KfSigkill.GatePipeGrowth := gatePipeGrowth safe
  have fatal : KfSigkill.FatalOnlyKills := KfSigkill.fatalOnlyKills_of KfSigkill.readEmpty path
    (KfSigkill.statusFill_of_growth growth) (KfSigkill.outputFill_of_growth growth)
    (KfSigkill.statusStep noTrap writer) KfSigkill.forkFresh KfSigkill.reporterFinal
  intro h s
  exact childOutcome_of_routed (fun boot _ => reached (reached_of_bootPrefix boot))
    (fun inv => Extra.KernelStop.pid1NoStaleWait inv) (fun e => Extra.KernelStop.pid1WaitRelease e)
    (fun _ _ => True) (fun inv _ _ => Sub.MTruncate.childPresentWired Pid1Prov.outputSpill inv)
    (fun _ => trivial) voluntary fatal fills
    (fun e => Sub.KfChild.read_positive e) drain readers held

/-- The fatal-loader path is determined by the saved exec and its handler. -/
theorem childOutcome_of_reporter (safe : Llama2c.PrefixConfined engineElf)
    (reached : ∀ {h s}, Reached installed h s → ∃ w, Invariant installed h s w)
    (voluntary : NoVoluntaryExits) (noTrap : KfSigkill.PreExecNoTrap)
    (writer : KfSigkill.ChildWriteReader) (fills : WriteFills) (drain : PipeDrain)
    (readers : StatusReaders) (held : StatusHeld) : ChildOutcome installed :=
  fun h s => childOutcome_at_fork safe reached voluntary noTrap preExecExecPath writer fills drain readers held h s

/-- Both initial and blocked writes have a reader of this child's status pipe.
The pending syscall's descriptor comes from the reporter's saved arguments. -/
theorem childWriteReader_of_frame (fds : Sub.Pid1OpenSites.Pid1FdsFrame)
    (writeFd : KfSigkill.ChildWriteFd) : KfSigkill.ChildWriteReader := by
  intro h s w tid inv src other gate
  refine KfSigkill.childWriteReader_of_live writeFd ?_ inv src other gate
  intro h' s' w' t frame _ _ _ pre f tail p ph split birth live _ resume
  exact statusReaderWhileLive fds frame split birth live resume

theorem childOutcome_of_writeFd (safe : Llama2c.PrefixConfined engineElf)
    (reached : ∀ {h s}, Reached installed h s → ∃ w, Invariant installed h s w)
    (fds : Sub.Pid1OpenSites.Pid1FdsFrame) (writeFd : KfSigkill.ChildWriteFd)
    (voluntary : NoVoluntaryExits) (noTrap : KfSigkill.PreExecNoTrap)
    (fills : WriteFills) (drain : PipeDrain) (readers : StatusReaders) (held : StatusHeld) :
    ChildOutcome installed :=
  fun h s => childOutcome_of_reporter safe reached voluntary noTrap (childWriteReader_of_frame fds writeFd)
    fills drain readers held h s

end ProvableZdr.Gate.Proof.Sub.ChildExec
