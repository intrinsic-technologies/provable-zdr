import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineCredsJoint
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineCredsSolo
import ProvableZdr.Gate.LinuxLemmas.Mmap

/-!
# The `cap_mmap_addr` floor at a recorded child site (lean-x86)

`KernelData.capMmapFloor` is 0 for a caller with `CAP_SYS_RAWIO` and the DAC `vm.mmap_min_addr`
otherwise. `brk` refuses growth from below it (`check_brk_limits`) and an anonymous `mmap` hint
below it is refused (`cap_mmap_addr`). At a recorded child syscall site the joint caller
(`jointCapInputs`) and the standalone caller (`soloCapInputs`) both lack `CAP_SYS_RAWIO` and both
machines carry the deployed DAC floor, so the two floors agree.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- At a recorded child syscall site the joint and standalone `cap_mmap_addr` floors agree. -/
theorem siteCapFloor {b req weights run loaded j s jt st e past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    j.external.capMmapFloor = s.external.capMmapFloor := by
  obtain ⟨jointRaw,jointDac⟩ := jointCapInputs site
  obtain ⟨soloRaw,soloDac⟩ := soloCapInputs launch safe hist live site.solo.found
  exact LinuxLemmas.capMmapFloor_eq
    (by simp [KernelData.currentTask?,site.joint.current,site.joint.found])
    (by simp [KernelData.currentTask?,site.solo.current,site.solo.found])
    (jointRaw.trans soloRaw.symm) (jointDac.trans soloDac.symm)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
