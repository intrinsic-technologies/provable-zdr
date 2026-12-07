import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputFinish
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineLaunchSource
import ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuter

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

private theorem postForkSilent_holds : PostForkSilent :=
  fun inv site step call pid active => PostForkRows.postForkSilent inv site step call pid active

private theorem readPipeAt_holds {marked : Bool} : ReadPipeAt marked :=
  fun inv saved _ _ => PostForkRows.launchReadPipe inv saved

/-- The machine and the monitor agree on the full record at the successful-child join. -/
theorem childJoin_closed : ChildJoin :=
  let source : ReachedSource := fun inv => inv.sourceFacts
  childJoin_of_readPipes source callReturns_holds killPhase_holds postForkSilent_holds
    ChildAssembly.waitSite readPipeAt_holds readPipeAt_holds (zeroed source memset1_holds) prepare_holds

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
