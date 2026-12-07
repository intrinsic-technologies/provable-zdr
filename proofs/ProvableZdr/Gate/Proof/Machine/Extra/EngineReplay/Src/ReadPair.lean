import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.LiveSiteExtra
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadDataReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadReject
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadFileSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ModelFileJoint

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- The launch puts at least the two newline bytes in stdin and leaves stdout empty. -/
theorem startedPipesDistinct {b req weights run loaded joint}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint) :
    run.source ≠ run.sink := by
  have seed := launch.2.2
  rw [started] at seed
  obtain ⟨start,_,_,_,_,_,_,_,_,_,input,output⟩ := seed
  intro same
  rw [same,output] at input
  simpa [Llama2c.stdin] using (congrArg List.length input)

theorem recordedPipesDistinct {run loaded j s} (origin : ReplySiteOrigin run loaded j s) : run.source ≠ run.sink := by
  have atSource {x y} (record : RecordedReplySource run loaded x y) : run.source ≠ run.sink := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rec,_,launch,_⟩ := record
    exact startedPipesDistinct launch rec.started
  cases origin with
  | source rec | afterRun rec | afterNetwork rec => exact atSource rec

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
