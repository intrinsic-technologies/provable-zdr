import ProvableZdr.Gate.Proof.MachineProcsNetwork
import ProvableZdr.Gate.Proof.MachineProcsSteps
import ProvableZdr.Gate.LinuxLemmas.Fvpl

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The reached kernel publishes child exits without parking an allocation
reply in the notification slot. Intermediate syscall states use the table
facts independently. -/
structure ReachedFacts (k : KernelData) (child : Option Tid) : Prop extends Facts k child where
  clear : k.notifyingChild = none

theorem ReachedFacts.backing {k u : KernelData} {child back} (old : ReachedFacts k child)
    (frame : u = {k with backing := back}) : ReachedFacts u child := by
  subst u
  exact ⟨old.toFacts.backing rfl,old.noNotification⟩

/-- The idle engine rejects replies when there is no queued notification. -/
theorem ReachedFacts.idle_reply {s : KernelState} {child} (old : ReachedFacts s.external child)
    (idle : s.external.current = none) (answers) : Engine.step P s (.reply answers) = .reject := by
  simp [Engine.step,idle,old.noNotification]

end ProvableZdr.Gate.Proof.Procs
