import ProvableZdr.Gate.Contracts.CallSetup.LocalStores
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem samePCs : dispatcherEffects.map (fun row => row.pc.toNat) =
    dispatcherLocalStores.map DispatcherStore.pc := by rfl

/-- At each of the 1,426 sp-relative stores the actual engine update is
exactly the byte evaluator used in the cleanup and return-slot proofs. -/
theorem dispatcher_local_backing {h s u i es} (m : Control.MachineControl h s)
    (active : Control.selected s) (site : s.RIP.toNat ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = {s.external with
      backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} := by
  rw [←samePCs] at site
  obtain ⟨row,_,pc⟩ := List.mem_map.mp site
  exact (row.step m active (BitVec.toNat_inj.mp pc).symm run).2

end ProvableZdr.Gate.Proof.CallSetup
