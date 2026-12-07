import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ChildArm
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlags

/-! # Slice C with the fork flags supplied

`ParentForkFlags` and `ParentSkipsChildArm` are proved word for word in `MTruncate/ForkFlags.lean`
(`Sub.MTruncate.parentForkFlags`, `Sub.MTruncate.parentSkipsChildArm`).
So `PostForkNumbers` holds outright and `LaunchActive` holds modulo `LaunchStarting`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser Sub.Pid1OpenSites.Launch

theorem parentForkFlags_wired : ParentForkFlags := Sub.MTruncate.parentForkFlags

theorem parentSkipsChildArm_wired : ParentSkipsChildArm := Sub.MTruncate.parentSkipsChildArm

/-- Slice C: `PostForkNumbers`, no premises. -/
theorem postForkNumbers_wired : PostForkNumbers := postForkNumbers' parentSkipsChildArm_wired

/-- Slice C: `LaunchActive` from `LaunchStarting` alone. -/
theorem launchActive_wired (starting : LaunchStarting) : LaunchActive :=
  launchActive_of_flags starting parentForkFlags_wired

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
