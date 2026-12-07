import P256.Proofs.Field.Inverse.SafeGcd.Path
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.RawReach

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse.SafeGcd
attribute [local instance] bodyBindings

/-- Propagate a control-flow invariant along the precise nested return path.
The invariant can carry different live flags and saved pointers at each PC. -/
theorem pairPath {w : Wrapper} (image : (operation w).2.image = .p256)
    {e : Edge} {initial f g n m first size s final pc} (v : EntryView e.after initial)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (path : ReturnPath (returnBoundary s) (returnBoundary initial) size s final)
    (outside : ¬ AtBoundary (returnBoundary s) s) (ip : final.RIP = (returnBoundary s).rip)
    (base : P256At image v first pc (fun _ => False)) (inv : RamState → RamState → KernelState → Prop)
    (start : ∀ {p k}, KeyReady (fun _ => False) s p k → inv s p k)
    (peer : ∀ {r p k u}, SameProcessView k u → inv r p k → inv r p u)
    (ready : ∀ {r p k}, inv r p k → KeyReady (fun _ => False) r p k)
    (step : ∀ {j r p k}, Advances (returnBoundary s) j s r → ¬ AtBoundary (returnBoundary s) r →
      KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after (first+j) r p k → inv r p k → ∀ i,
        ∃ t q u, KeyOwned (keyBodyTable w (p256Key image)) (returnBoundary initial) v.watch (p256Owned w e)
          r p k i t q u ∧ inv t q u) :
    P256At image v (first+size) (returnBoundary s).rip (fun _ => False) := by
  let table := keyBodyTable w (p256Key image)
  let hereAt := KeyReach table (p256Owned w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
  have entry {r p k} (here : hereAt first r p k) : inv r p k := by
    cases Option.some.inj (here.rawAdvances.1.symm.trans entered)
    exact start (base.paired.2 here)
  have advance {j r p k} (lo : first ≤ j) (hi : j < first + size) (here : hereAt j r p k)
      (state : inv r p k) : ∀ i, ∃ t q u, KeyOwned table (returnBoundary initial) v.watch (p256Owned w e)
        r p k i t q u ∧ inv t q u := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
    obtain ⟨x,out,inn,off⟩ := path.before outside (by omega : a < size)
    cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans out))
    exact step inn off here state
  have atTick {j r p k} (here : hereAt j r p k) (lo : first ≤ j) (hi : j ≤ first+size) : inv r p k :=
    here.blockInduction src (fun _ => inv) entry (fun view h => peer view h) (fun lo hi h state => advance lo hi h state) lo hi
  refine ⟨⟨?_,fun here => ready (atTick here (by omega) (by omega))⟩,?_⟩
  · intro j r p k here lt i
    by_cases early : j < first
    · exact base.paired.1 here early i
    obtain ⟨t,q,u,own,_⟩ := advance (by omega) lt here (atTick here (by omega) (by omega)) i
    exact ⟨t,q,u,own⟩
  · intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans path.advances))
    exact ip

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
