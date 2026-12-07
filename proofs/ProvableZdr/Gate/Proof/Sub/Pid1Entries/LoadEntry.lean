import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Supply
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRun

/-! # `Receive.LoadEntry` from the walk

The read-section walk (`Walk.run`, its data layer) at every reached state, its deliveries
(`walkGoal`) and the read edge (`readEdge_holds`) give the arrival at the LOAD entry, hence
`Receive.LoadEntry`. Every input is a theorem of the main proof or of this directory; this module
imports neither `Skeleton.ZdrInstance` nor `Crypto.LateCalls`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- The walk's main-proof facts. -/
theorem walkPremises : Premises :=
  ⟨reachedMachine, Coverage.gateTransferCoverage_local, ZdrInstance.pid1LiveFramesOwn,
    ZdrInstance.pid1RetAlignedOwn, fun inv => inv.extra.session⟩

/-- The walk's deliveries. -/
theorem walkGoal : WalkGoal := walkGoal_of_run walkPremises (Walk.run walkPremises)

/-- The LOAD entry. -/
theorem loadEntry_holds : Receive.LoadEntry := loadEntry_of_walk walkGoal readEdge_holds

end ProvableZdr.Gate.Proof.Pid1Entries
