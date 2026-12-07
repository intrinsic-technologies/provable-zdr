import ProvableZdr.Gate.Contracts.Receive.AttestSubmittedDriver
import ProvableZdr.Gate.Proof.AttestMonitorPremises
import ProvableZdr.Gate.Contracts.Receive.AttestDrawInterval
import ProvableZdr.Gate.Contracts.Wire.AttestSubmissionHistory

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls Contracts.Wire

/-! # Discharging the after-step premises of `attest_site_emission`

Each lemma here reduces one named premise of `attest_site_emission` to
facts that the machine-invariant proof already states. -/

/-- The machine invariant is preserved by every accepted step
(`MachineInv.step`). -/
def MachineInvStep (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → Engine.step P s d = .next u es → MachineInv u

/-- The PID 1 endpoint fields carried by the machine invariant
(`mi.pid1.pid1Quiet`, `mi.pid1.pid1Process`, `mi.pid1.noKvm`). -/
def MachinePid1Fields (MachineInv : KernelState → Prop) : Prop :=
  ∀ {u}, MachineInv u → Cleanup.Pid1SignalsQuiet u.external ∧ Pid1ProcessFacts u.external ∧
    LinuxUserProofs.VM.NoKvm u.external

/-- Named premise: the edge facts of an emitting completion at the ATTEST
site (`effect_edge_facts`, given source and target `MachineInv`). -/
def AttestReturnEdgeFacts (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c →
    MachineInv u → EdgeFacts installed ⟨s,d,u,es⟩

/-- `AttestReturnMachineFields` from the target machine invariant. -/
theorem attest_return_machine_fields {MachineInv : KernelState → Prop}
    (step : MachineInvStep MachineInv) (pid1 : MachinePid1Fields MachineInv)
    (edges : AttestReturnEdgeFacts MachineInv) : AttestReturnMachineFields MachineInv := by
  intro h s w d u es c edge
  have target : MachineInv u := step edge.inv edge.machine edge.step
  exact ⟨edges edge target,pid1 target⟩

end ProvableZdr.Gate.Proof
