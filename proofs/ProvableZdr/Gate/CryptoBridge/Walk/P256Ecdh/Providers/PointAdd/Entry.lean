import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.EntryState
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Add
attribute [local instance] bodyBindings

private abbrev saves : List StackPush.Site :=
  [⟨0x1051f0,0x1051f1,.reg 5⟩, ⟨0x1051f1,0x1051f3,.reg 15⟩,
   ⟨0x1051f3,0x1051f5,.reg 14⟩, ⟨0x1051f5,0x1051f7,.reg 13⟩,
   ⟨0x1051f7,0x1051f9,.reg 12⟩, ⟨0x1051f9,0x1051fa,.reg 3⟩]

private theorem saveRows : StackPush.Sequence table saves 0x1051f0 0x1051fa := by
  unfold saves
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

private theorem frameRows : RegisterEffect.Sequence table 3 0x1051fa (fun _ => False) 0x105207 (fun _ => False) := by
  apply RegisterEffect.Sequence.cons (target := 0x105201) (after := fun _ => False)
    (action := .write (fun _ => False)) (by check_register_row) (fun _ hf => hf)
  apply RegisterEffect.Sequence.cons (target := 0x105204) (after := fun _ => False)
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .cons (action := .keep) (by check_register_row) (fun _ hf => hf) .stop

/-- Six saved registers, the 584-byte allocation, and both argument moves,
at any nested depth of any P-256 invocation. -/
theorem pointAddEntry {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret outer initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (start : P256At image v tick 0x1051f0 (fun _ => False))
    (containsStack : ∀ a, (Stack.region s 920).Contains a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a) :
    ∃ t, Advances (returnBoundary initial) 9 s t ∧ EntryState s t (returnBoundary initial) ∧
      P256At image v (tick+9) 0x105207 (fun _ => False) := by
  let key : (operation w).2.image ≠ .aesGcm := fun eq => by simp [image] at eq
  obtain ⟨t,run,raw⟩ := pointAddEntryExact pre
  have pushes := forWrapper (key := key) image (fun body => StackPush.Sequence body saves 0x1051f0 0x1051fa) saveRows
  have saved := StackPush.Sequence.runWithin key v rc ep call machine valid fp cursor path pre.stack
    (fun a hit page => pre.avoids _ (by simp) a hit (.inr page)) containsStack pushes start (depth := 0)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      simp) (Nat.le_refl _) (by decide) (by decide)
  have seq := forWrapper (key := key) image (fun body =>
    RegisterEffect.Sequence body 3 0x1051fa (fun _ => False) 0x105207 (fun _ => False)) frameRows
  have frame := RegisterEffect.Sequence.run key v rc ep call machine valid fp cursor seq saved.1
  exact ⟨t,run,raw,by simpa [saves] using frame⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
