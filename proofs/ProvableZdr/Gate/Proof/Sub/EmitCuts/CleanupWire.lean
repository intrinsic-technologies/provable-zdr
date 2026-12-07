/- The cleanup leaf with every input but the named handler facts wired. -/
import ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupAssembly
import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.Machine.Cut.Arrival
import ProvableZdr.Gate.Proof.Machine.Pid1PauseWait
import ProvableZdr.Gate.Proof.Sub.EmitCuts.WrapperSetup
import ProvableZdr.Gate.Proof.Sub.Kept.OverflowChain
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.LaunchChain
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.LaunchBranch
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.CleanupControl
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenArgs

/-! # The cleanup leaf at the instance level

`notReleaseTurn_wired` has the statement of `terminalCleanup.notReleaseTurn_of_source` given the
named facts below; its other inputs are wired here:

* the machine-level arguments: `stepSafe`, `machineInv_step`, `cut_arrival`,
  `effect_machine_fields`, `effect_edge_facts`;
* `CleanupIssuedPc`: `Pid1Sites.cleanupIssuedPc` with `Kept.Overflow.overflow_chain`,
  `launchReturnChain` and `launchReturnBranch`;
* `PauseWaitsAt`: `pid1_pause_wait`;
* `OpenCallArgs`: `Pid1OpenSites.Launch.openCallArgs_of`;
* the source and machine fields of `CleanupInputs`: `Invariant.prefixMachineInv`, `currentKernelPc`,
  `Cut.lowPagesClear_arrival`, `machineInv_step`, `WrapperSetup.wrapper_setup` (a copy of `HandlerWalks.wrapper_setup`).

Its call site is `Release.lean`'s `terminalCleanup`, which imports this module's dependencies. -/

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs
open Cleanup (ReleaseTurn IssuedCall)

/-- The effect-dependent `CleanupInputs` of an emitting cleanup call. -/
structure CleanupEffect (h : List Edge) (s : KernelState) (d : Decision) (u : KernelState)
    (es : List Event) (c : Call) : Prop where
  pending : SendPendingCut installed (h ++ [⟨s, d, u, es⟩])
  attempts : AttemptRefinement installed (history (h ++ [⟨s, d, u, es⟩]))
  images : Control.ImageLayout (h ++ [⟨s, d, u, es⟩]) u
  backing : Control.PrivateBacking u
  privateWrites : Control.PrivateWrites u.external
  lifetime : ChildLifetime (h ++ [⟨s, d, u, es⟩]) u
  killReturned : KillReturned ⟨s, d, u, es⟩ c

/-- NAMED INPUT (C2). -/
def CleanupEffectAt : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → NetworkDecision d = false →
    engineTurn s d = false → gateSite h s d = .cleanup → ¬ ReleaseTurn s d →
    Engine.step P s d = .next u es → Emitting h s d → ¬ GateCase.Covered h s d →
    IssuedCall h ⟨s, d, u, es⟩ c → CleanupEffect h s d u es c

theorem cleanupIssuedPc_closed : Cleanup.C1.CleanupIssuedPc :=
  Pid1Sites.cleanupIssuedPc (fun inv sel pc => Kept.Overflow.overflow_chain inv sel pc)
    Pid1Sites.launchReturnChain Pid1Sites.launchReturnBranch

/-- The cleanup open arguments follow from the PID-1 table at each archived source. -/
theorem openCallArgs : Cleanup.C1.OpenCallArgs :=
  Pid1OpenSites.Launch.openCallArgs_of (fun inv => Kept.parts_of_src inv.sourceFacts)
    (fun inv => inv.sourceFacts)

theorem pauseWaitsAt_closed : Cleanup.C1.PauseWaitsAt :=
  fun inv => pid1_pause_wait inv.prefixMachineInv inv

/-- Recover the kernel PC from the measured run census and the machine invariant
at each earlier source. -/
theorem currentKernelPc {h s w} (inv : Invariant installed h s w) : CurrentKernelPc s :=
  QuietPid1.current_kernel_pc_of
    (Census.run_census_of_coverage Coverage.gateTransferCoverage_local
      Receive.pid1VisibleKept_closed (fun i => reached_machineInv i))
    (fun i => reached_machineInv i) inv

theorem cleanupInputsAt_of (effect : CleanupEffectAt) : CleanupInputsAt := by
  intro h s w d u es c inv mi pmi net engine site cut step emit covered issued
  have e := effect inv mi net engine site cut step emit covered issued
  exact ⟨pmi, currentKernelPc inv, Cut.lowPagesClear_arrival inv mi step, machineInv_step inv mi step,
    fun active => WrapperSetup.wrapper_setup inv mi (fun i => Invariant.machineInv i) step
      issued.observed issued.parent active,
    e.pending, e.attempts, e.images, e.backing, e.privateWrites, e.lifetime, e.killReturned⟩

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
