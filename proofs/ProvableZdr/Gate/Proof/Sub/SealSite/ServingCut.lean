import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.SealSite.ServingSource

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser CallSetup

/-- The serving facts at the predecessor of the reply seal call. -/
theorem sealServing {h s w} (inv : Invariant installed h s w) (_mi : MachineInv s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x403aec) :
    ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
      bytesAt s 0x5510d0 (littleBytes 8 w.next) :=
  sealServing_of_spill Pid1Prov.outputSpill inv sel pc

end ProvableZdr.Gate.Proof.Sub.SealSite
