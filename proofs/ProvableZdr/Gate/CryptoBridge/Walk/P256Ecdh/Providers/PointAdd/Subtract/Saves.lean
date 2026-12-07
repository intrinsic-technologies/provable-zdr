import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import P256.Proofs.Field.Subtract.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

private def subSaves : List StackPush.Site := [⟨0x113f20,0x113f22,.reg 14⟩,⟨0x113f22,0x113f23,.reg 3⟩,⟨0x113f23,0x113f24,.reg 0⟩]

private theorem subSaveRows : StackPush.Sequence table subSaves 0x113f20 0x113f24 := by
  unfold subSaves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

/-- Save R14, RBX and the scratch word at the subtraction entry. -/
theorem fieldSubtractSaves {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (pre : P256.Proofs.Field.BinaryFieldPre s (returnBoundary initial) 0x113f20 24) :
    let key : (operation w).2.image ≠ .aesGcm := fun eq => by simp [image] at eq
    let inside := w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat
    let atPC := RegisterEffect.AtPC (keyBodyTable w key) inside (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    atPC tick 0x113f20 live → (∀ a, (Stack.region s 24).Contains a → inside a) →
    ∃ u, P256.Proofs.Field.Subtract.Entry s u (returnBoundary initial) ∧ atPC (tick+3) 0x113f24 live := by
  intro key inside atPC start containsStack
  have rows := forWrapper (key := key) image (fun body => StackPush.Sequence body subSaves 0x113f20 0x113f24) subSaveRows
  obtain ⟨u,raw⟩ := P256.Proofs.Field.Subtract.entry_correct pre
  have saved := StackPush.Sequence.runWithin key v rc ep call machine valid fp src path pre.stack
    (fun a mem page => pre.avoids _ (by simp) a mem (.inr page)) containsStack rows start (depth := 0)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      simp) (Nat.le_refl _) (by decide) (by decide)
  exact ⟨u,raw,saved.1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
