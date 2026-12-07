import ProvableZdr.Gate.Proof.Sub.SealSite.ServingSource
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Sleep
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.SleepSiteClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSite
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSteps
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMachine
import ProvableZdr.Gate.Proof.Sub.GenModel.BlockedShown
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept Pid1OpenSites

/-- The authenticated request starts the measured launch, whose deadline wake enters collection. -/
theorem killPhase_holds : Launch.KillPhase := by
  have p := Pid1Entries.mainStackPremises
  have start : Launch.LaunchStarting := Launch.launchStarting_ofK Sub.MTruncate.ReqEntry.launchReqEntryArrival
    (fun inv => parts_of_inv inv) p.coverage p.onlyStart p.replyFrame p.resumeFrame p.liveFrames p.retAligned
    p.visibleKept p.machine Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen
  intro h s w inv selected ip
  exact Kill.killPhase_ofSite (fun before => before.sourceFacts)
    (PhaseWindows.sleepSite_closed start Pid1Prov.outputSpill) inv selected ip

theorem Plain.callReturns_holds : Plain.CallReturns := by
  intro h s w d u es task entry ctx inv run found carries shown
  exact arrival_call (y := ⟨s,d,u,es⟩) (fun inv => parts_of_inv inv)
    Sub.GenModel.blockedShownByResume inv run found carries shown

end ProvableZdr.Gate.Proof.Sub.SealSite
