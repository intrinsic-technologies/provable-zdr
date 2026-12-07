import ProvableZdr.Gate.CryptoBridge.Walk.BlockInduction
import ProvableZdr.Gate.CryptoBridge.Walk.Allocate

namespace ProvableZdr.Gate.Proof.Crypto
open CryptoBridge Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- The three regular machine states and status flags at a scalar block boundary. -/
structure KeyReady (live : StatusFlag → Prop) (r p : RamState) (k : KernelState) : Prop where
  ram : ReadyToStep r
  shadow : ReadyToStep p
  kernel : ReadyToStepAt 0 false k
  flags : SameFlags live r k
  shadowFlags : SameFlags live p k

theorem KeyReady.peer {live r p k u} (state : KeyReady live r p k) (view : SameProcessView k u) :
    KeyReady live r p u :=
  ⟨state.ram, state.shadow, view.cpu ▸ EngineProjection.ready_replaceKernel _ _ _ _ state.kernel,
    view.cpu ▸ state.flags, view.cpu ▸ state.shadowFlags⟩

/-- Transport a single checked row's successor property to an arbitrary
reached prefix at the following tick, with any number of intervening peers. -/
theorem KeyReach.afterOne {text} {table : BodyTable text} {inside b watch full small origin f g n m}
    (src : KeyCursor b watch f g n m full small origin)
    {atTick : Nat} (post : RamState → RamState → KernelState → Prop)
    (peer : ∀ {r p k u}, SameProcessView k u → post r p k → post r p u)
    (next : ∀ {r p k}, KeyReach table inside b watch full small origin atTick r p k →
      ∀ i, ∃ t q u, KeyOwned table b watch inside r p k i t q u ∧ post t q u)
    {r p k} (here : KeyReach table inside b watch full small origin (atTick+1) r p k) : post r p k := by
  generalize count : atTick+1 = j at here
  induction here with
  | entry => omega
  | peer prev other step ih =>
    obtain ⟨_, _, _, _, cur⟩ := prev.cursor src
    obtain same | no := cur.solo.interleaving (fun _ _ => False) other step
    · exact peer same (ih count)
    · exact no.elim
  | @owned j r p k t q u i prev big little linux _ _ _ _ _ _ ih =>
    obtain rfl : atTick = j := by omega
    obtain ⟨_, _, _, owned, result⟩ := next prev i
    cases Option.some.inj (big.symm.trans owned.bare)
    cases Option.some.inj (little.symm.trans owned.restricted)
    cases (Step.Result.next.inj (linux.step.symm.trans owned.ordinary.step)).1
    exact result

/-- The six key-image wrappers have three ready machines and all status flags
paired at every reached position immediately following stack allocation. -/
theorem KeyReach.readyAfterAllocation {h e ret state initial f g n m r p k}
    (w : Wrapper) (args : (operation w).1) (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (entry : e.after.RIP.toNat = (operation w).2.entry) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (w.saves.length+1) r p k) : KeyReady (fun _ => True) r p k := by
  apply here.afterOne src _ (fun same ready => ready.peer same)
  intro a p k prev i
  obtain ⟨_, _, _, _, cur⟩ := prev.cursor src
  obtain ⟨t, q, u, owned, rr, pr, kr, flags, shadow⟩ := reachedAllocationReady w args key v reached ep call entry machine valid fp prev cur i
  exact ⟨t, q, u, owned, rr, pr, kr, flags, shadow⟩

end ProvableZdr.Gate.Proof.Crypto
