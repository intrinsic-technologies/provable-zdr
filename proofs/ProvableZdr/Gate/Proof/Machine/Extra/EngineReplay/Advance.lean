import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Controls
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SeedStep
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.StepCases
import ProvableZdr.Gate.Proof.Sub.GenModel.UserStep

/-!
# The replay step from the source facts

`replayStep` is the step of `InvariantExtra.replay_step` (`Machine/Extra.lean`). The
decisions `stepOfDecisions` does not close are split by kind. The child's committed exec seeds the
replay (`seedStep`), with the host controls from their carried fact. The other kinds are named
premises, one per `ReplayDecision` constructor.

`Machine/Extra.lean` defines `SourceFacts`, so it cannot import the host-controls carrier. The step
is meant to be called where the extra step is assembled (`PendingFork.lean`).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- The accepted exec has the original stream endpoints and file layout, plus the
committed image and its backing allocation bounds for the fork's request. -/
def SeedFacts : Prop :=
  ∀ {h s w answers u es tid}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
    ExecSeed h ⟨s,.reply answers,u,es⟩ tid

/-- A run of the current task that is not a direct child pass, a direct PID-1 pass or a completed
child run (`AdvanceRun`). -/
def AdvanceRun : Prop :=
  ∀ {h s w input u es tid}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some tid → ¬ DirectChildRun s input → ¬ DirectParentRun s input →
    ¬ CompletedChildRun s input → Engine.step P s (.run input) = .next u es →
    EngineReplay (h ++ [⟨s,.run input,u,es⟩]) u

/-- A reply to the current task that commits no exec (`AdvanceReply`). -/
def AdvanceReply : Prop :=
  ∀ {h s w answers u es tid}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some tid → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

/-- A schedule other than reselecting a live current task (`AdvanceSchedule`). -/
def AdvanceSchedule : Prop :=
  ∀ {h s w tid u es}, Invariant installed h s w → SourceFacts h s → ¬ LiveSchedule h s tid →
    Engine.step P s (.schedule tid) = .next u es → EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u

/-- A resume of PID 1, or of a child that is not the engine and not paused (`AdvanceResume`). -/
def AdvanceResume : Prop :=
  ∀ {h s w tid answers u es}, Invariant installed h s w → SourceFacts h s →
    (tid = pid1 ∨ childExecutable s tid ≠ some 4) →
    (tid = pid1 ∨ ¬ ∃ t entry, s.external.task? tid = some t ∧ t.phase = .blocked entry .pause) →
    Engine.step P s (.resume tid answers) = .next u es →
    EngineReplay (h ++ [⟨s,.resume tid answers,u,es⟩]) u

/-- A network event while the outstanding child is selected at a call with further handler reads
(`AdvanceNetwork`). -/
def AdvanceNetwork : Prop :=
  ∀ {h s w id ev u es tid t}, Invariant installed h s w → SourceFacts h s →
    outstandingChild h = some tid → s.external.current = some tid → s.external.task? tid = some t →
    (∃ entry, t.phase = .syscall entry ∧ ¬ (t.signalPending = false ∧ Nonempty (StartupCall entry))) →
    Engine.step P s (.network id ev) = .next u es → EngineReplay (h ++ [⟨s,.network id ev,u,es⟩]) u

/-- `userStepControls`. -/
theorem userStep : UserStepControls := Sub.GenModel.userStepControls

/-- The archive gives the machine invariant at every earlier source. -/
theorem sourceMachines {h s} (src : SourceFacts h s) : ∀ e ∈ h, MachineInv e.before := by
  intro e mem
  obtain ⟨pre, tail, split⟩ := List.append_of_mem mem
  exact (src.past split).1.1

/-- Replay an accepted edge using the supplied engine prefix-safety proof. -/
theorem replayStepOfSafeFromSource (safe : Llama2c.PrefixConfined engineElf) (handlers : SourceExecQuiet)
    (frame : SourceImageFrame) (live : ExecLive) (seed : SeedFacts) (fresh : SeedOutput)
    (rows : SeedFiles)
    (retry : TrapRetryCore) (core : RunCore)
    (run : AdvanceRun) (reply : AdvanceReply) (schedule : AdvanceSchedule)
    (resume : AdvanceResume) (network : AdvanceNetwork)
    {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s d = .next u es) : EngineReplay (h ++ [⟨s,d,u,es⟩]) u := by
  apply stepOfDecisions inv src.machine src.extra.replay src.extra.stop safe accepted
  intro decision
  cases decision with
  | run input selected direct parent completed =>
    exact run inv src selected direct parent completed accepted
  | reply answers selected =>
    by_cases hit : ∃ tid, executed ⟨s,.reply answers,u,es⟩ tid = true
    · obtain ⟨tid, hit⟩ := hit
      exact seedStepFromSource inv src src.machine src.extra.replay accepted hit (sourceMachines src)
        src.extra.childTrack handlers frame live (seed inv src accepted hit) fresh rows
        (hostControls_source userStep retry core inv src)
    · exact reply inv src selected (fun t => by simpa using (not_exists.mp hit t)) accepted
  | schedule tid change => exact schedule inv src change accepted
  | resume tid answers peer other => exact resume inv src peer other accepted
  | network id ev child selected row pending => exact network inv src child selected row pending accepted

end ProvableZdr.Gate.Proof.Extra.EngineReplay
