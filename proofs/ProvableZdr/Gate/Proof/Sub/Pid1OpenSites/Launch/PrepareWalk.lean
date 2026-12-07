import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalkCore
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # `PrepareSite` from the history induction

The walk itself is in `PrepareWalkCore`, free of the history induction. This module takes the
machine invariant and `PrepInv` from `Invariant.sourceFacts`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup CryptoBridge

/-- `PrepareSite` with the machine invariant and `PrepInv` taken from the invariant's source facts
(`Invariant.sourceFacts`, `Pid1Prov.prepInv_of_source`). It inherits the main-proof sorries of
`Invariant.sourceFacts`. -/
theorem prepareSite (starting : LaunchStarting) : PrepareSite :=
  prepareSite_of (fun inv => inv.sourceFacts.machine)
    (fun inv => Pid1Prov.prepInv_of_source inv inv.sourceFacts) starting

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
