import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Sub.GenModel.SoloCore
import ProvableZdr.Gate.TraceProofs.ReplyDispatch

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A silent returning packet gives another admitted user state. Its saved-context restore
preserves Current_Event, which lets the engine's user readiness certify the pending site. -/
theorem eventOfReturn {b req weights run loaded j s jt st e past k t answers v}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSite run j s jt st e) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) (current : k.current = some run.tid)
    (step : Engine.step P s (.reply answers) = .next (replyAfter s run.tid k t e v) []) :
    j.Current_Event = .No_Event := by
  let next := replyAfter s run.tid k t e v
  let last : Edge := ⟨s,.reply answers,next,[]⟩
  have more := (privconst% ProvableZdr.Gate.TraceProofs.DecisionReplay ProvableZdr.Gate.FrameProofs.append_edges)
    hist (show AdmittedEdges s [last] next from ⟨rfl,step,rfl⟩)
  have running : (next.external.task? run.tid).map Task.phase = some .user := by
    change (((k.setTask run.tid {t with phase := .user}).task? run.tid).map Task.phase) = _
    simp [task?_setTask]
  have clean := Sub.GenModel.soloUserCore_of ready launch more (by
    intro x mem
    rcases List.mem_append.mp mem with prior | atEnd
    · exact live x prior
    · cases List.mem_singleton.mp atEnd; rfl) current running
  exact (congrArg (·.Current_Event) site.related.view).trans clean.event

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
