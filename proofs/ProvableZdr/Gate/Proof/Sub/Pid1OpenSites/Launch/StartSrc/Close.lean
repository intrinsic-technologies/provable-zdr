import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc.Walk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc.Suppliers
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.InterfaceAt
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack
import ProvableZdr.Gate.Proof.Crypto.LateCallOfInv
import ProvableZdr.Gate.Proof.Certificates
import ProvableZdr.Gate.Proof.Crypto.Messages
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

/-! # `LaunchStartingAt` (the open lemma of `SealSite/KillPhaseSrc.lean`)

At PID 1's launch header 0x400eb5, at a reached state with source facts, the session is starting
the request (`PreClock`). It is `Launch.launchStarting_ofK` (`Launch/StartO1.lean`) with the walk
on `InvSrc` (`StartSrc.launchStarting_of`, `StartSrc/Walk.lean`), every premise supplied from the
source facts, and nothing in the closure importing the history induction:
* O1 `windowSite_src` and K `reqEntry_src` (`StartSrc/Suppliers.lean`);
* the engine's parts, the machine invariant and the live frames: fields of the source facts;
* `Pid1OnlyStartEntersMain` and `Pid1RetAlignedOwn`: `Pid1Entries.onlyStartAt_of_src`,
  `retAlignedAt_of_src`;
* the reply and resume frames and the visible context: the main proof's `Pid1Phase.reply`,
  `Pid1Phase.resume` and `Receive.pid1VisibleKept_closed`, which take no source facts;
* the AES open: its setup from the source facts at the CALL (`Crypto.LateCalls.gcmOpenAt`) and the
  contract `Crypto.gcmOpen`; the image certificate `Crypto.aesGcmCertificate`.
The main proof's `GateTransferCoverage` is not needed: its two uses in the walk read only the prior
transfers of the source facts (`last_relative_arrival_on`, `r12_at_request_solo_on`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc
open Spec Spec.Gate LinuxUser CallSetup

theorem machine_src : MachineSrc := fun g => g.src.machine

theorem liveFrames_src : LiveFramesSrc := fun g => g.src.extra.liveFrames

theorem retAligned_src : RetAlignedSrc := fun g => Pid1Entries.retAlignedAt_of_src g.src g.toInvariant

theorem onlyStart_src : OnlyStartSrc := fun g => Pid1Entries.onlyStartAt_of_src g.src g.toInvariant

theorem parts_src : ∀ {h s w}, InvSrc h s w → Sub.Kept.Parts h s := fun g => Sub.Kept.parts_of_src g.src

theorem auth_src : AuthSrc :=
  ⟨fun g => Crypto.LateCalls.gcmOpenAt g.toInvariant g.src, ProvableZdr.Gate.Proof.Crypto.gcmOpen⟩

/-- `LaunchStarting` on `InvSrc`. -/
theorem launchStarting_src : LaunchStartingSrc :=
  launchStarting_of windowSite_src reqEntry_src parts_src onlyStart_src Pid1Phase.reply
    Pid1Phase.resume liveFrames_src retAligned_src Receive.pid1VisibleKept_closed machine_src
    Crypto.aesGcmCertificate auth_src

/-- **`LaunchStartingAt`**: PID 1 enters the launch at 0x400eb5 with the session starting the
request, at every reached state with source facts. -/
theorem launchStartingAt_holds : LaunchStartingAt :=
  fun inv src sel rip => launchStarting_src ⟨inv, src⟩ sel rip

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSrc
