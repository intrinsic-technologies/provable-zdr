import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady

namespace ProvableZdr.Gate.Proof.Crypto
open CryptoBridge X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Every reached instruction before the boundary can step on all three
machines. At the boundary, every interleaving retains the selected live flags. -/
def PairedPrefix {text} (table : BodyTable text) (inside : Nat → Prop) (b : ReturnBoundary)
    (watch : BitVec 64 → Prop) (initial small : RamState) (origin : KernelState)
    (endTick : Nat) (live : StatusFlag → Prop) : Prop :=
  let reached := KeyReach table inside b watch initial small origin
  (∀ {j r p k}, reached j r p k → j < endTick → ∀ i, ∃ t q u,
    KeyOwned table b watch inside r p k i t q u) ∧
    ∀ {r p k}, reached endTick r p k → KeyReady live r p k

/-- Extend a checked entry prefix by a block whose rows preserve readiness and
the indicated flags. The induction includes peers at both block boundaries. -/
theorem PairedPrefix.extend {text} {table : BodyTable text} {b inside watch full small origin f g n m live}
    (src : KeyCursor b watch f g n m full small origin) {first last}
    (old : PairedPrefix table inside b watch full small origin first live) (order : first ≤ last)
    (step : ∀ {j r p k}, KeyReach table inside b watch full small origin j r p k → first ≤ j → j < last →
      KeyReady live r p k → ∀ i, ∃ t q u, KeyOwned table b watch inside r p k i t q u ∧ KeyReady live t q u) :
    PairedPrefix table inside b watch full small origin last live := by
  have ready {j r p k} (here : KeyReach table inside b watch full small origin j r p k)
      (lo : first ≤ j) (hi : j ≤ last) : KeyReady live r p k := by
    exact here.blockInduction src (fun _ => KeyReady live) old.2 (fun view old => old.peer view)
      (fun lo hi here ready => step here lo hi ready) lo hi
  refine ⟨?_, fun here => ready here order (Nat.le_refl _)⟩
  intro j r p k here hi i
  by_cases earlier : j < first
  · exact old.1 here earlier i
  have lo := Nat.le_of_not_lt earlier
  obtain ⟨t,q,u,owned,_⟩ := step here lo hi (ready here lo (Nat.le_of_lt hi)) i
  exact ⟨t,q,u,owned⟩

end ProvableZdr.Gate.Proof.Crypto
