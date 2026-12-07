import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Contracts.Receive.LoadControlSite
import ProvableZdr.Gate.Contracts.Receive.MainStackLoad
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadArmSite

/-! # `LoadCrypto` from the main proof's suppliers

`Receive.loadCrypto_of` with the premises `ZdrInstance` gives `siteLoadEmission`, each taken from
the module that proves it (none of them is `Skeleton.ZdrInstance`), and `Receive.LoadCallSite` from
the forward invariant of the LOAD arm (`LoadArmSite.lean`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- `ZdrInstance.loadMainStack`, from the same suppliers. -/
theorem loadMainStack_holds : Receive.LoadMainStack :=
  Receive.loadMainStack_of_premises mainStackPremises.coverage mainStackPremises.onlyStart
    Pid1Phase.reply Pid1Phase.resume ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn
    Receive.pid1VisibleKept_closed reachedMachine

theorem loadCrypto_holds (site : Receive.LoadCallSite) : Receive.LoadCrypto :=
  Receive.loadCrypto_of site ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn
    Receive.pid1VisibleKept_closed reachedMachine loadEntry_holds loadMainStack_holds
    Crypto.p256Certificate Crypto.hkdfCertificate Crypto.aesGcmCertificate
    Crypto.LateCalls.sec1Decode
    (Crypto.LateCalls.ecdh_of_frames ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn)
    (Crypto.LateCalls.publicKey_of_frames ZdrInstance.pid1LiveFramesOwn
      ZdrInstance.pid1RetAlignedOwn)
    Crypto.LateCalls.labeledExtract Crypto.LateCalls.labeledExpand
    (Crypto.LateCalls.gcmOpen_of_frames ZdrInstance.pid1LiveFramesOwn
      ZdrInstance.pid1RetAlignedOwn)

/-- The site at the creating open's CALL (`LoadArm.loadArmSite`). -/
theorem loadCallSite_holds : Receive.LoadCallSite := fun inv sel pc => LoadArm.loadArmSite inv sel pc

theorem loadCrypto_closed : Receive.LoadCrypto := loadCrypto_holds loadCallSite_holds

/-- The monitor phase at the taken LOAD rejection branches. -/
theorem loadFailReady_holds : Receive.LoadFailReady :=
  Receive.loadFailReady_of (fun inv sel pc =>
    (LoadArm.linv_of_inv inv).arm _ (Sub.Kept.here_capture sel)
      (by rcases pc with r | r <;> rw [Sub.WeightsArm.capture_rip, r] <;> decide)) ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn
    Receive.pid1VisibleKept_closed reachedMachine loadEntry_holds loadMainStack_holds
    Crypto.p256Certificate Crypto.hkdfCertificate Crypto.aesGcmCertificate
    Crypto.LateCalls.sec1Decode
    (Crypto.LateCalls.ecdh_of_frames ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn)
    (Crypto.LateCalls.publicKey_of_frames ZdrInstance.pid1LiveFramesOwn
      ZdrInstance.pid1RetAlignedOwn)
    Crypto.LateCalls.labeledExtract Crypto.LateCalls.labeledExpand
    (Crypto.LateCalls.gcmOpen_of_frames ZdrInstance.pid1LiveFramesOwn
      ZdrInstance.pid1RetAlignedOwn)

end ProvableZdr.Gate.Proof.Pid1Entries
