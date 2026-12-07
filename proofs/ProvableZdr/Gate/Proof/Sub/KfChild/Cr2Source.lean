import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Sub.KfChild.Cr2Step

/-! # Saved fault addresses stay 0, from the source facts alone

`cr2_zero_of_invariant` reads `Invariant.machineInv`, so it cannot be used inside the history
induction that proves `MachineInv` (the seed step). This form carries `Clear` along
`SourceFacts.carriedState`, which hands each step the source state's `MachineInv` from the
archived facts instead. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser

/-- Every saved fault address (`signalFault.cr2`) of every task is 0, given only the invariant's
history and the source facts of its edges. -/
theorem cr2_zero_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ tid task, s.external.task? tid = some task → task.signalFault.cr2 = 0 :=
  SourceFacts.carriedState (X := fun s => Clear s.external)
    (fun _ loaded => boot_clear loaded) (fun mi old step => step_clear mi step old) inv src

end ProvableZdr.Gate.Proof.Sub.KfChild
