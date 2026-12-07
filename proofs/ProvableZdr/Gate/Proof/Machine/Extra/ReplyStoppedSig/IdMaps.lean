import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitInitHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings
import ProvableZdr.Gate.Contracts.Boot.Resources

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs

def Maps (k : KernelData) : Prop := k.hostFacts.uidMap = .known IdMap.initial ∧ k.hostFacts.gidMap = .known IdMap.initial

private theorem bootHost {b s} (loaded : sBoot installed gateElf b = some s) :
    Maps s.external := by
  have fromLoad {arg cfg ch s} (load : Loader.load P Qemu.image arg cfg ch pid1 = .ok s)
      (host : Maps (Loader.build P Qemu.image arg cfg ch pid1).external) :
      Maps s.external := by
    rwa [VM.load_ok_eq_build load Qemu.image_static]
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact fromLoad (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded)) ⟨rfl,rfl⟩

private theorem maps_history {h s} (reach : Reached installed h s)
    (stable : ∀ e ∈ h, e.after.external.hostFacts = e.before.external.hostFacts) :
    Maps s.external := by
  induction reach with
  | boot ok loaded => exact bootHost loaded
  | @snoc h s d u es earlier edge ih =>
    unfold Maps
    rw [show u.external.hostFacts = s.external.hostFacts from stable ⟨s,d,u,es⟩ (by simp)]
    exact ih (fun e mem => stable e (List.mem_append_left _ mem))

theorem idMaps {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Maps s.external := by
  apply maps_history inv.reached
  intro e mem
  obtain ⟨n, idx⟩ := List.getElem?_of_mem mem
  obtain ⟨_, prior⟩ := inv.prefix n e idx
  exact Sub.KfFields.HostSettings.step prior (src.prefixMachine e mem) (reached_edge_step inv.reached mem)

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
