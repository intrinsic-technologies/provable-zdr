import ProvableZdr.Gate.Census.Prov.PointerCheck
import ProvableZdr.Gate.Census.Prov.Table

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine WriteCensus

/-- A measured pointer store preserves every gate byte outside the selected
object. At a shared helper, the same alternative supplies its return word. -/
theorem pointerStore_frame_of_table {h s w i u es site}
    (inv : Invariant installed h s w) (on : Control.selected s)
    (listed : s.RIP.toNat ∈ pointerStorePCs) (found : pointerStoreAt s.RIP.toNat = some site)
    (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ alt ∈ site.alternatives, ∃ a, alt.object.start.At h a ∧
      (∀ call ∈ alt.caller.toList, (returnGuard 0 call).Holds h s (ThreadContext.capture s)) ∧
      ∀ b, (b < a ∨ a + alt.object.capacity ≤ b) → Control.gateByte u b = Control.gateByte s b := by
  obtain ⟨⟨pc,kind⟩,mem,ip,kindEq⟩ := pointerStore_measured listed found
  have frame := WriteCensus.All.allEntries_spec (pc,kind) mem inv on (BitVec.toNat_inj.mp ip.symm) step
  obtain ⟨alt,selected,⟨a,start,_,inside⟩,caller⟩ := pointerStore_of_table facts found
  refine ⟨alt,selected,a,start,caller,?_⟩
  intro b outside
  apply frame.1
  intro write
  change kind.MayWrite s b at write
  change kind = site.kind at kindEq
  rw [kindEq] at write
  have captured : site.kind.MayWrite ((ThreadContext.capture s).install s) b := by
    cases k : site.kind <;> simpa [k, WriteKind.MayWrite] using write
  obtain ⟨lo,hi⟩ := inside b captured
  omega

end ProvableZdr.Gate.Proof.Census.Prov
