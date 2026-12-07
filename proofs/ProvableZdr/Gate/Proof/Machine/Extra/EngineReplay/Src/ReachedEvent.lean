import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers

/-! # The event latch at a pending site, from the standalone return

The main-proof reply lemmas take `j.Current_Event = .No_Event` at the pending site. The paired
relation equates the two processor views, and the standalone reply that returns to user mode
restores a saved context without touching the latch. `EngineUserReady` at the returned state
then clears it. `eventOfReturn` is the case where the restored entry is the pending one. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- `eventOfReturn` for any restored entry (`arch_prctl(ARCH_SET_FS)` restores an edited one). -/
theorem eventOfSavedReturn {b req weights run loaded j s jt st e past k t answers saved v}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSite run j s jt st e) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) (current : k.current = some run.tid)
    (step : Engine.step P s (.reply answers) = .next (replyAfter s run.tid k t saved v) []) :
    j.Current_Event = .No_Event := by
  let next := replyAfter s run.tid k t saved v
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
