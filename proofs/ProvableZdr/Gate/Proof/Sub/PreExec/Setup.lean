import ProvableZdr.Gate.Proof.Sub.PreExec.Cases
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ForkSource
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Extra Extra.ChildTrack ChildExecPath

/-- The two pointer words are needed at the actual fork in this walk. The existing
setup path supplies the remaining instructions, including an execve that returns. -/
theorem setup_runs_of_source {h s w i} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (spill : ForkWordSrc 0x447a98 0x44e008) (config : ForkWordSrc 0x44e018 pathAddress)
    (kept : PathState.OutsideKept) : RunCase .setup h s i := by
  intro tid pre f tail p j other owner gate cut birth live walk
  obtain ⟨⟨_, before⟩, facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have bytes := birth_bytes_src spill config before facts birth (last_segment (cut ▸ inv.reached)).1
  have exec : PathState.ExecReplyPath := ExecIsolation.ExecReplyPathProof.execReplyPath_of ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  rcases PathState.live_setup_path_of_bytes inv src other exec kept cut birth live bytes walk with outside | path
  · rcases outside owner.task (TaskAt.lookup owner.toTaskAt) with engine | ⟨work, exiting⟩
    · exact (gate engine).elim
    · cases (Procs.user_of_isUser owner.user).symm.trans exiting
  · exact PathState.setup_runs path walk.last owner i

end ProvableZdr.Gate.Proof.Sub.PreExec
