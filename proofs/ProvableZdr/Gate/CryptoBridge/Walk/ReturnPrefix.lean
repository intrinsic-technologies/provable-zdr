import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix
import ProvableZdr.Gate.Proof.Crypto.KeyInvocation

namespace ProvableZdr.Gate.Proof.Crypto
open CryptoBridge X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Spec Spec.Gate Prelude
attribute [local instance] bodyBindings

/-- The raw cursor still has a last instruction, including when peers have
taken arbitrarily many intervening steps. -/
theorem KeyReach.beforeReturn {text} {table : BodyTable text} {inside b watch initial small origin r p k f g fuel m j}
    (src : KeyCursor b watch f g fuel m initial small origin)
    (here : KeyReach table inside b watch initial small origin j r p k) : j < fuel := by
  obtain ⟨left,_,hlen,_,atCursor⟩ := here.cursor src
  have pos : 0 < left := by cases atCursor.fullPath <;> omega
  omega

/-- A physical prefix through the final RET covers every owned row of the
call. Its length is tied to the primitive's exact execution on the chosen RAM. -/
theorem KeyRowsFor.ofReturnPrefix {w : Wrapper} (key : (operation w).2.image ≠ .aesGcm)
    (prove : ∀ (args : (operation w).1) {h e ret state initial} (v : EntryView e.after initial),
      Reached installed h e.before → Endpoint installed h e.before state → CryptoCall (operation w).2.image e ret →
      e.after.RIP.toNat = (operation w).2.entry → (operation w).2.callerLayout e → (operation w).2.observed e.after args →
      MachineReady initial → (operation w).2.valid initial args → Footprint v (operation w).2.image →
      ∃ fuel f live, UniqueExecution initial fuel f ∧ PairedPrefix (keyBodyTable w key)
        (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
        (returnBoundary initial) v.watch initial (runnerRAM v) e.after fuel live) :
    KeyRowsFor w (keyBodyTable w key) := by
  intro args h e ret state initial v rc ep call entry layout obs machine valid fp j r p k here n m f g _ i
  obtain ⟨fuel, final, _, run, paired⟩ := prove args v rc ep call entry layout obs machine valid fp
  obtain ⟨_,_,src⟩ := keyCursorAtCall w args key v rc ep call machine valid fp run
  exact paired.1 here (here.beforeReturn src) i

end ProvableZdr.Gate.Proof.Crypto
