import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenHandler
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteImage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenPath
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection

/-- On a just-issued call, standalone entry coverage also supplies the saved
pathname on both sides, indexed by the actual solo prefix at the site. -/
theorem coveredOpenPaths {b req weights run loaded j s jt st e past}
    (policy : SavedEntryPolicy) (launch : runqLaunch gateElf b req weights run loaded)
    (site : ChildSyscallSite run j s jt st e) (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    Llama2c.OpenPathOk j (Engine.syscallArguments e.context).arg1 ∧
    Llama2c.OpenPathOk s (Engine.syscallArguments e.context).arg1 := by
  obtain ⟨ref,_,_,entry⟩ := pendingSyscall?_of site.solo.current site.solo.found site.solo.phase
  have path := (policy launch hist live ref).2 (entry ▸ nr)
  rw [entry] at path
  refine ⟨?_,path⟩
  obtain ⟨a,b,rho,atJ,atS,pages⟩ := site.related.ext.pages
  obtain ⟨sp,atSp,bytes⟩ := path
  cases Option.some.inj (atS.symm.trans atSp)
  exact ⟨a,atJ,by rwa [pages.readPrefix]⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
