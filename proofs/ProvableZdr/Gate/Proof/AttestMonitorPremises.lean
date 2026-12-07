import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Proof.AttestSiteEmission
import ProvableZdr.Gate.Contracts.Receive.AttestDrawMonitor
import ProvableZdr.Gate.Contracts.Wire.AttestResponseMonitor

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls Contracts.Wire

/-- One more edge advances the monitor by one observation. -/
theorem monAt_snoc (h : List Edge) (e : Edge) :
    monAt installed (h ++ [e]) = {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
  simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem nsm_replies_le_one (e : Edge) : (installed.nsm.observe e).2.length ≤ 1 := by
  have one : ∀ o : Option ByteArray, o.toList.length ≤ 1 := by intro o; cases o <;> simp
  exact one _

/-- Named premise: an NSM ioctl completion at the ATTEST site happens in the
monitor's NSM phase and submits exactly the request the monitor expects
(`attest_submission_from_histories` gives the submitted request,
`attest_expected_request` the expected one). -/
def AttestIoctlExpected (MachineInv : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c → c.nr = 16 →
    ∃ key request, (monAt installed h).session.phase = .nsm key ∧
      (monAt installed h).session.actions.back? = some (.attest request) ∧
      (installed.nsm.observe ⟨s,d,u,es⟩).1 = [request]

end ProvableZdr.Gate.Proof
