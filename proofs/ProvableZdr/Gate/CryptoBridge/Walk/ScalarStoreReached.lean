import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreStep
import ProvableZdr.Gate.CryptoBridge.Walk.GuardedTrace
import ProvableZdr.Gate.Proof.Crypto.KeyImage

namespace ProvableZdr.Gate.CryptoBridge.ScalarStore
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Apply a raw block trace at its actual consumed tick. The entry view and
reached deployment supply both instruction fetches, current mappings, private
backing, and the selected task for the ordinary PID 1 step. -/
theorem reached {h e cursor ret initial f g n m before length tick start r p k}
    (w : Wrapper) (args : (operation w).1) (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (reachedCall : Reached installed h e.before)
    (ep : Endpoint installed h e.before cursor) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) before initial start)
    (trace : _root_.Crypto.StoreTrace (keyBodyTable w key).guardedRamWrites? (returnBoundary initial) start length
      (fun addr => w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat addr.toNat))
    (index : tick < length)
    (here : KeyReach (keyBodyTable w key)
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after (before+tick) r p k)
    {x : ScalarStore} (registered : Registered (keyBodyTable w key) x) (position : k.RIP = x.pc)
    {live : StatusFlag → Prop} (bigFlags : SameFlags (Incoming x.op live) r k) (smallFlags : SameFlags (Incoming x.op live) p k)
    (bigInputs : x.FlagInputEq r k) (smallInputs : x.FlagInputEq p k) (defined : ∀ f, live f → Live x.op f)
    (pr : ReadyToStep p) (kr : ReadyToStepAt 0 false k) (i : StepInputs) : ∃ t q u,
      KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
        (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
        r p k i t q u ∧ ReadyToStep t ∧ ReadyToStep q ∧ ReadyToStepAt 0 false u ∧
        SameFlags live t u ∧ SameFlags live q u := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨row, found, ready, guard, bound⟩ := here.guardedAtTick entry trace index
  rw [cur.fullCPU.rip] at found
  obtain ⟨big, small, text, separate⟩ := here.images key v reachedCall ep call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨_, bytes, codeR, codeK⟩ := keyRowFetch key big text cur.fullCPU.rip found
  obtain ⟨_, _, codeP, _⟩ := keyRowFetch key small text cur.smallCPU.rip found
  have deploy := deploymentAtCall reachedCall ep call
  obtain ⟨ref, selected⟩ := here.selected src (by obtain ⟨x, h, _⟩ := deploy.user; exact ⟨x, h⟩)
  have entryResident := keyResidentAtEntry w v reachedCall ep call fp
  exact owned registered fp here position found cur.fullCPU cur.smallCPU bigFlags smallFlags bigInputs smallInputs defined
    ref selected ready pr kr codeR codeP codeK bytes ((here.space src) ▸ entryResident)
    (fun _ => watchFootprint fp src entryResident) separate guard bound i

end ProvableZdr.Gate.CryptoBridge.ScalarStore
