import ProvableZdr.Gate.TraceProofs.ChildReplySite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkPackets

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The two machines at the current replay record, before consuming another decision. -/
def RecordedReplySource (run : ChildRun) (loaded j s : KernelState) : Prop :=
  ∃ h w i q joint b req weights past, Invariant installed h j w ∧ SourceFacts h j ∧
    Recorded h i q run joint ∧ Current h i q run.tid ∧ runqLaunch gateElf b req weights run loaded ∧
    ProjectionPrefix run joint loaded run.steps past s ∧ NextSource run past j s

/-- A pending reply may already be recorded, be freshly issued on a matched run, or
remain pending across a joint network event that the standalone execution skips. -/
inductive ReplySiteOrigin (run : ChildRun) (loaded : KernelState) : KernelState → KernelState → Prop
  | source {j s} : RecordedReplySource run loaded j s → ReplySiteOrigin run loaded j s
  | afterRun {j s input finish next events} : RecordedReplySource run loaded j s →
      Engine.step P j (.run input) = .next finish events →
      Engine.step P s (.run input) = .next next events → ReplySiteOrigin run loaded finish next
  | afterNetwork {j s socket event finish events} : RecordedReplySource run loaded j s →
      Engine.step P j (.network socket event) = .next finish events → ReplySiteOrigin run loaded finish s

/-- Facts supplied by a recorded site in addition to the paired pending machine contexts. -/
structure ChildSyscallSiteSrc (run : ChildRun) (loaded j s : KernelState) (jt st : Task)
    (entry : SyscallEntry) : Prop extends ChildSyscallSite run j s jt st entry where
  origin : ReplySiteOrigin run loaded j s
  targets : ReplyFdTargets run j s
  inputBytes : Llama2c.pipeBytes j run.source = Llama2c.pipeBytes s soloPorts.source
  inputWriter : j.external.pipeHasWriter run.source = s.external.pipeHasWriter soloPorts.source

/-- The recorded-site version of the per-number handler. -/
def ReplyHandlerSrc (run : ChildRun) (loaded : KernelState) (n : Nat) : Prop :=
  ∀ {j s jt st e answers finish events past}, ChildSyscallSiteSrc run loaded j s jt st e →
    (Engine.syscallNumber e.context).toNat = n →
    AdmittedEdges loaded past s → (∀ edge ∈ past, Ladder.exitStatus? edge.events = none) →
    Engine.step P j (.reply answers) = .next finish events → ReplyPair run j s finish answers events

theorem ReplyHandlerSrc.ofHandler {run loaded n} (handler : ReplyHandler run loaded n) :
    ReplyHandlerSrc run loaded n := fun site => handler site.toChildSyscallSite

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
