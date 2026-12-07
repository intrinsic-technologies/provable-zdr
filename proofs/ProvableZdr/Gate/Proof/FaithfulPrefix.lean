import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- Apply a machine field's boot and step proofs to an archived prefix.
Each step gets the protocol cursor that was current at its own source. -/
theorem Invariant.inductSource {m : Model} {field : KernelState → Prop}
    (boot : ∀ {b s}, BootOk m gateElf b → sBoot m gateElf b = some s → field s)
    (advance : ∀ {g s w d u es}, Invariant m g s w → field s →
      Engine.step P s d = .next u es → field u)
    {h last w} (inv : Invariant m h last w) : field last := by
  suffices ∀ {g s}, Reached m g s → ∀ {cursor}, Invariant m g s cursor → field s from
    this inv.reached inv
  intro g s reach
  induction reach with
  | boot ok loaded => intros; exact boot ok loaded
  | @snoc pre state d u es _ accepted previous =>
    intro cursor archive
    let edge : Edge := ⟨state,d,u,es⟩
    obtain ⟨prior,snapshot⟩ := archive.prefix pre.length edge (by simp [edge])
    have source : Invariant m pre state prior := by simpa [edge] using snapshot
    exact advance source (previous source) accepted

end ProvableZdr.Gate.Proof
