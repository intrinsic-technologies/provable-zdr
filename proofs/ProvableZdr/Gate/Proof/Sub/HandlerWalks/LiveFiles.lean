import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveDefs
import ProvableZdr.Gate.Proof.Machine.ChildWalk

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The file frame preserves pipe targets even when a description's offset changes. -/
theorem PipeFrame.of_files {k u : KernelData} (files : FilesKept k u) (pipes : u.pipes = k.pipes) :
    PipeFrame k u := by
  refine PipeFrame.of_parts (fun {i f p} got tgt => ?_) (fun hp => by rwa [pipes])
  obtain ⟨g, old, _, target⟩ := files.opened i f got
  refine ⟨i, g, old, ?_⟩
  rcases target with eq | ⟨_, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, eq, _⟩
  · exact eq.symm.trans tgt
  all_goals rw [eq] at tgt; cases tgt

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
