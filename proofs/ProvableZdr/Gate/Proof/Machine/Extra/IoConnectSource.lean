import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ChildWaits

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- An engine cannot wait, and the pre-exec child can only pause or write to a pipe. -/
theorem connectOwner (safe : Llama2c.PrefixConfined engineElf) {h s w id t e f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? id = some t) (phase : t.phase = .blocked e (.socket (.vsock (.connect f)))) :
    id = pid1 := by
  apply Classical.byContradiction
  intro child
  by_cases engine : childExecutable s id = some 4
  · exact src.extra.replay.noWaiting safe child found engine e (.inl ⟨_,phase⟩)
  rcases ChildTrack.childWait_of_blocked src.extra.childTrack inv.endpoint.refined.lifetime.domain
      child engine found phase with ⟨_,bad⟩ | ⟨_,_,_,_,_,bad⟩ <;> cases bad

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
