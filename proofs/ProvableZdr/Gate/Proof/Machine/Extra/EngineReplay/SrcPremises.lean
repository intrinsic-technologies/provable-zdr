import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PremiseTypes
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchBack
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkFiles
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketFiles
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecFrame
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ChildProcessor
import ProvableZdr.Gate.Proof.Sub.GenModel.SoloCore
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ChildWaits

/-! Source-local inputs to the accepted engine replay step. Archive facts are available at the
current edge and at each strictly earlier edge of its history. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection Extra.ChildTrack Sub.ExecIsolation Sub.ChildExecPath

def Pid1HoldsSocketsSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → KernelStop.SocketsInPid1Table s

def ExecPathSrc : Prop :=
  ∀ {h s w} {tid : Tid} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → SourceFacts h s → MachineInv s → tid ≠ pid1 →
    s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 59 →
    ∃ S, ExecPathStable s call S

def SeedReadFactsSrc : Prop :=
  ∀ {h s w u es answers tid}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
    ExecSeedWindow h ⟨s,.reply answers,u,es⟩ tid ∧
      ∀ {b pre fork tail i req weights}, Origin h s b → ForkAt h tid pre fork tail i req weights →
        ∀ (call : KernelData.PendingSyscall s.external tid) (v : ExecRead) {ip sp k},
          s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 59 →
          v.kernel = s.external → v.task = call.task →
          v.Holds (Engine.syscallArguments call.entry.context) tid ip sp k →
          let l := Llama2c.deployment b.limits
            (Llama2c.Deploy.Admitted.root gateElf b.minor (weights.toList.drop Llama2c.hdrLen))
            (promptField req 0).toList (promptField req 512).toList
          execCredentials call.task.credentials = l.credentials ∧ v.input = Llama2c.input ∧
            v.process.limits = l.inherited.limits

def LiveProcessorSrc : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {tid : Tid} {p : AttemptChannels}
    {pre : List Edge} {f : Edge} {tail : List Edge} {ph : ChildTrack.Phase},
    Invariant installed h s w → SourceFacts h s → tid ≠ pid1 → h = pre ++ f :: tail → Birth pre f tid p →
    (∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid) →
    Walk rules tid p f.after tail ph s → Sub.ChildAssembly.PreEngine ph → ¬ Outside s tid → ChildProcessor s tid

abbrev EngineUserReadySrc : Prop := Sub.GenModel.EngineUserReady

def ParentPendingCallsSrc : Prop :=
  ∀ {h s w tid t}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    s.external.task? tid = some t → ∀ call : KernelData.PendingSyscall s.external pid1,
      (Engine.syscallNumber call.entry.context).toNat ∈ [3,62,230,61]

def ParentCloseSleepWaitSrc : Prop :=
  ∀ {h s w answers u es c}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    ¬ EngineFree s → (Edge.mk s (.reply answers) u es).call = some c → c.nr ∈ [3,230,61] →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

def AdvanceParentEngineRunSrc : Prop :=
  ∀ {h s w input u es}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → ¬ DirectParentRun s input → ¬ EngineFree s →
    Engine.step P s (.run input) = .next u es → EngineReplay (h ++ [⟨s,.run input,u,es⟩]) u

def EngineReplyPairSrc : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved},
    Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → j.external.current = some run.tid → j.external.task? run.tid = some t →
    t.phase = .syscall saved → (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group →
    Unkilled j run.tid → Engine.step P j (.reply answers) = .next finish events →
    ∃ next, ReplyOutcome run j s finish next answers events

def ExitGroupWalkSrc : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint →
    Current h i q run.tid → runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .syscall saved →
    (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group →
    childExecutable j run.tid = some 4 →
    Engine.step P j (.reply answers) = .next finish events →
    ∃ past' next,
      ProjectionPrefix {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} joint loaded
        (run.steps ++ [⟨j,.reply answers,finish,events⟩]) past' next ∧
      NextSource {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} past' finish next

def ExitStageUnpaidSrc : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t work},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    run.steps.flatMap Edge.events = past.flatMap Edge.events →
    j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .exiting work →
    Engine.step P j (.reply answers) = .next finish events →
    ∃ past' next,
      ProjectionPrefix {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} joint loaded
        (run.steps ++ [⟨j,.reply answers,finish,events⟩]) past' next ∧
      NextSource {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} past' finish next

def EngineRunEnabledSrc : Prop :=
  ∀ {h j w idx q i finish events run joint b req weights loaded past s mid next}
    {jr : KernelData.UserExecution j.external run.tid},
    Invariant installed h j w → SourceFacts h j → Recorded h idx q run joint →
    Current h idx q run.tid → childExecutable j run.tid = some 4 →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.userExecution? run.tid = some jr → Attempt.run P j jr i = .syscall mid →
    Engine.step P j (.run i) = .next finish events →
    Engine.step P s (.run i) = .next next events →
    RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
    ∀ (_ : KernelData.PendingSyscall finish.external run.tid) ans u es,
      Engine.step P finish (.reply ans) = .next u es → ∃ v ev, Engine.step P next (.reply ans) = .next v ev

def EngineRunTrapSrc : Prop :=
  ∀ {h s w i u es tid} {jr : KernelData.UserExecution s.external tid},
    Invariant installed h s w → SourceFacts h s → s.external.current = some tid → tid ≠ pid1 →
    childExecutable s tid = some 4 → s.external.userExecution? tid = some jr →
    (∃ trap after, Attempt.run P s jr i = .trap trap after) →
    Engine.step P s (.run i) = .next u es → EngineReplay (h ++ [⟨s,.run i,u,es⟩]) u

abbrev PrefixSafeSrc : Prop := Llama2c.PrefixConfined engineElf

abbrev SinkReaderHeldSrc : Prop := Sub.KfFields.SinkReply.SinkReaderHeld

abbrev EngineReleaseFilesSrc : Prop := EngineReleaseFiles

abbrev Pid1ChildWaitsSrc : Prop := Sub.ChildReadEnds.Pid1ChildWaits

abbrev NetworkFilePacketsSrc : Prop := NetworkFilePackets

/-! Inputs for `NextSource.output`, the stdout pipe relation between the joint and the standalone
machine. They are separate from the eighteen inputs above. -/

/-- At the accepted exec the active attempt's stdout pipe is as `pipe2` allocated it: no chunk
has been queued and no page has been released into its cache. The reader is in `ExecSeedWindow`. -/
abbrev SeedOutputSrc : Prop := SeedOutput

/-- A paired `write` or `writev` reply of the live engine keeps the stdout pipe relation, for a
complete, partial, failed or blocked transfer. The recorded current attempt ties `run.sink` to the
engine's stdout descriptors. -/
def WriteOutputSrc : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved next},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → j.external.current = some run.tid → j.external.task? run.tid = some t →
    t.phase = .syscall saved →
    ((Engine.syscallNumber saved.context).toNat = Llama2c.SYS_write ∨
      (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_writev) →
    Unkilled j run.tid → Engine.step P j (.reply answers) = .next finish events →
    ReplyOutcome run j s finish next answers events →
    ∀ t', finish.external.task? run.tid = some t' → t'.exitWork = none →
      ∃ p q, finish.external.pipe? run.sink = some p ∧ next.external.pipe? soloPorts.sink = some q ∧
        p.buffers = q.buffers ∧ p.cachedPages = q.cachedPages ∧
        finish.external.pipeHasReader run.sink = true ∧ next.external.pipeHasReader soloPorts.sink = true

/-- A paired reply of the live engine's call other than `write`, `writev` and `exit_group` keeps
the stdout pipe relation: neither side queues or drains a chunk or drops the reader. -/
def ReplyOutputKeptSrc : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved next},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → j.external.current = some run.tid → j.external.task? run.tid = some t →
    t.phase = .syscall saved →
    (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_write →
    (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_writev →
    (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group →
    Unkilled j run.tid → Engine.step P j (.reply answers) = .next finish events →
    ReplyOutcome run j s finish next answers events →
    ∀ t', finish.external.task? run.tid = some t' → t'.exitWork = none →
      ∃ p q, finish.external.pipe? run.sink = some p ∧ next.external.pipe? soloPorts.sink = some q ∧
        p.buffers = q.buffers ∧ p.cachedPages = q.cachedPages ∧
        finish.external.pipeHasReader run.sink = true ∧ next.external.pipeHasReader soloPorts.sink = true

/-! Inputs for `NextSource.files`, the descriptor relation between the joint engine and its
standalone run. The remaining steps keep the relation by a frame of the engine's rows. -/

/-- At the accepted exec the engine's descriptors, its descriptor table and its input pipe are
those of each compatible standalone launch. -/
abbrev SeedFilesSrc : Prop := SeedFiles

/-- A paired reply of the live engine's call other than `exit_group` keeps the descriptor
relation: `open` and `close` change the same slots of both tables, a `read` of the input consumes
the same chunks on both sides, and every other call leaves the engine's tables and the input pipe
alone. -/
def ReplyFilesSrc : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved next},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded → ProjectionPrefix run joint loaded run.steps past s →
    NextSource run past j s → j.external.current = some run.tid → j.external.task? run.tid = some t →
    t.phase = .syscall saved →
    (Engine.syscallNumber saved.context).toNat ≠ Llama2c.SYS_exit_group →
    Unkilled j run.tid → Engine.step P j (.reply answers) = .next finish events →
    Engine.step P s (.reply answers) = .next next events →
    ∀ t', finish.external.task? run.tid = some t' → t'.exitWork = none → FilePair run finish next

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
