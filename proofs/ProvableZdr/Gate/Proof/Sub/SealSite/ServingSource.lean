import ProvableZdr.Gate.Proof.Sub.SealSite.Serving
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartO1
import ProvableZdr.Gate.Proof.Sub.MTruncate.LaunchOrigin
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs

/-! The request-entry walk supplies the start of the launch. The measured GCM
open uses the reached argument setup in `Crypto.LateCalls.gcmOpen`. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept

/-- The serving cut at the reply seal, from the output-read spill alone. -/
theorem sealServing_of_spill (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x403aec) :
    ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
      bytesAt s 0x5510d0 (littleBytes 8 w.next) := by
  have p := Pid1Entries.mainStackPremises
  refine sealServing_of_starting spill ?_ inv sel pc
  exact Sub.Pid1OpenSites.Launch.launchStarting_ofK
    Sub.MTruncate.ReqEntry.launchReqEntryArrival (fun inv => parts_of_inv inv)
    p.coverage p.onlyStart p.replyFrame p.resumeFrame p.liveFrames p.retAligned p.visibleKept
    p.machine Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen

end ProvableZdr.Gate.Proof.Sub.SealSite
