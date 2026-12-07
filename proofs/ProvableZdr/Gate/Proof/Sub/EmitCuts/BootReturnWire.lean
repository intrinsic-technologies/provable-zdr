import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.Machine.Cut.Arrival
import ProvableZdr.Gate.Proof.Sub.EmitCuts.WrapperSetup

/-! # Machine inputs for a boot socket return

The low-page cut, successor machine invariant, syscall setup and current kernel
PC follow from the source invariant. The ledger phase and socket storage enter
through the two predicates below. -/

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The attestation phase at a boot source. -/
def BootPhase : Prop :=
  ∀ {h s w}, Invariant installed h s w → siteAt h s = .boot →
    (monAt installed h).session.phase = .attest

/-- The storage fields across a boot socket action. -/
def BootSocketStorage : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → gateSite h s d = .boot →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 →
    Boot.SocketAction h ⟨s, d, u, es⟩ c → SocketStorage h ⟨s, d, u, es⟩

theorem bootReturnState_wired (phase : BootPhase) (storage : BootSocketStorage) :
    BootReturnState :=
  fun inv mi site step call pid action =>
    bootReturnWithPc inv mi site step call pid action
      ⟨inv.prefixMachineInv, Cut.lowPagesClear_arrival inv mi step, machineInv_step inv mi step,
        fun active => WrapperSetup.wrapper_setup inv mi (fun i => Invariant.machineInv i) step call pid active,
        phase inv (gateSite_parent_of_ne_launch site (by decide)),
        storage inv mi site step call pid action⟩
      (QuietPid1.current_kernel_pc_of
        (Census.run_census_of_coverage Coverage.gateTransferCoverage_local
          Receive.pid1VisibleKept_closed (fun i => reached_machineInv i))
        (fun i => reached_machineInv i) inv)

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
