import ProvableZdr.Gate.Proof.Crypto.KeyReach

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Induct over the owned tick count on a subinterval of the actual execution.
Peers can occur at either endpoint. Determinism identifies all three successors
from a row proof with the successors recorded by the reached prefix. -/
theorem KeyReach.blockInduction {text} {table : BodyTable text} {inside b watch full small origin f g n m}
    (src : KeyCursor b watch f g n m full small origin)
    {beginTick endTick : Nat} (holds : Nat → RamState → RamState → KernelState → Prop)
    (start : ∀ {r p k}, KeyReach table inside b watch full small origin beginTick r p k →
      holds beginTick r p k)
    (peer : ∀ {j r p k u}, SameProcessView k u → holds j r p k → holds j r p u)
    (next : ∀ {j r p k}, beginTick ≤ j → j < endTick →
      KeyReach table inside b watch full small origin j r p k → holds j r p k →
      ∀ i, ∃ t q u, KeyOwned table b watch inside r p k i t q u ∧ holds (j+1) t q u)
    {j r p k} (here : KeyReach table inside b watch full small origin j r p k)
    (lo : beginTick ≤ j) (hi : j ≤ endTick) : holds j r p k := by
  induction here with
  | entry =>
    obtain rfl : beginTick = 0 := by omega
    exact start .entry
  | peer prev other step ih =>
    obtain ⟨_, _, _, _, cur⟩ := prev.cursor src
    obtain same | no := cur.solo.interleaving (fun _ _ => False) other step
    · exact peer same (ih lo hi)
    · exact no.elim
  | @owned j r p k t q u i prev big little linux obs shadow frame ram sub away ih =>
    by_cases begins : j+1 = beginTick
    · subst beginTick
      exact start (prev.owned big little linux obs shadow frame ram sub away)
    · have lower : beginTick ≤ j := by omega
      obtain ⟨_, _, _, owned, post⟩ := next lower (by omega) prev (ih lower (by omega)) i
      cases Option.some.inj (big.symm.trans owned.bare)
      cases Option.some.inj (little.symm.trans owned.restricted)
      cases (Step.Result.next.inj (linux.step.symm.trans owned.ordinary.step)).1
      exact post

end ProvableZdr.Gate.Proof.Crypto
