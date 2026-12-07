import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedPush
import P256.Proofs.Sec1.Decode.Frame
import P256.Proofs.Sec1.Affine.Prologue
import P256.Proofs.Sec1Serialize.Prologue

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

private def decoderSaves : List StackPush.Site :=
  [⟨0x10e4e0,0x10e4e2,.reg 15⟩,⟨0x10e4e2,0x10e4e4,.reg 14⟩,⟨0x10e4e4,0x10e4e6,.reg 12⟩,⟨0x10e4e6,0x10e4e7,.reg 3⟩]

private theorem decoderPushes : StackPush.Sequence table decoderSaves 0x10e4e0 0x10e4e7 := by
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact StackPush.Sequence.stop

private theorem decoderAllocate : RegisterEffect.Registered table 0x10e4e7 0x10e4ee (.write (fun _ => True)) := by
  check_register_row

private def affineSaves : List StackPush.Site :=
  [⟨0x1100d0,0x1100d1,.reg 5⟩,⟨0x1100d1,0x1100d3,.reg 15⟩,⟨0x1100d3,0x1100d5,.reg 14⟩,⟨0x1100d5,0x1100d7,.reg 13⟩,⟨0x1100d7,0x1100d9,.reg 12⟩,⟨0x1100d9,0x1100da,.reg 3⟩]

private theorem affinePushes : StackPush.Sequence table affineSaves 0x1100d0 0x1100da := by
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact StackPush.Sequence.stop

private theorem affineAllocate : RegisterEffect.Registered table 0x1100da 0x1100e1 (.write (fun _ => True)) := by
  check_register_row

private def serializerSaves : List StackPush.Site :=
  [⟨0x110d70,0x110d71,.reg 5⟩,⟨0x110d71,0x110d73,.reg 15⟩,⟨0x110d73,0x110d75,.reg 14⟩,⟨0x110d75,0x110d77,.reg 13⟩,⟨0x110d77,0x110d79,.reg 12⟩,⟨0x110d79,0x110d7a,.reg 3⟩]

private theorem serializerPushes : StackPush.Sequence table serializerSaves 0x110d70 0x110d7a := by
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact StackPush.Sequence.stop

private theorem serializerAllocate : RegisterEffect.Registered table 0x110d7a 0x110d81 (.write (fun _ => True)) := by
  check_register_row

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
  (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include image key v rc ep call machine valid fp src in
private theorem prologue {j s pc mid stop sites inputBytes outputBytes reserve live}
    (path : Advances (returnBoundary initial) j initial s) (base : BodyAt w key v j pc live)
    (pre : CalleePre s (returnBoundary initial) pc inputBytes outputBytes reserve)
    (inside : ∀ a, (Stack.region s reserve).Contains a → outerFrame w e a)
    (fit : 8*sites.length ≤ reserve)
    (pushRows : StackPush.Sequence table sites pc mid)
    (allocation : RegisterEffect.Registered table mid stop (.write (fun _ => True))) :
    BodyAt w key v (j+sites.length+1) stop GuardOp.live := by
  have entry : StackAt (w := w) (key := key) v s j pc live 0 := ⟨base,fun here => by
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
    rw [eq]
    exact (BitVec.sub_zero _).symm⟩
  have rows : StackPush.Sequence (keyBodyTable w key) sites pc mid := by cases w <;> first | exact pushRows | cases image
  have row : RegisterEffect.Registered (keyBodyTable w key) mid stop (.write (fun _ => True)) := by
    cases w <;> first | exact allocation | cases image
  have saved := pushes key v rc ep call machine valid fp src rows path (Nat.le_refl _) entry pre.stack
    (fun a hit page => pre.avoids _ (by simp) a hit (Or.inr page)) inside (by simpa using fit) (by decide)
  exact saved.atPC.step key v rc ep call machine valid fp src row (fun _ _ => trivial)

include image key v rc ep call machine valid fp src in
theorem decoderPrologue {j s live bytes} (path : Advances (returnBoundary initial) j initial s)
    (base : BodyAt w key v j 0x10e4e0 live) (pre : P256.Proofs.Sec1.DecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3680).Contains a → outerFrame w e a) :
    BodyAt w key v (j+5) 0x10e4ee GuardOp.live ∧
      ∃ t, Advances (returnBoundary initial) (j+5) initial t ∧ P256.Proofs.Sec1.Decode.SavedEntry s t (returnBoundary initial) := by
  have atRow := prologue image key v rc ep call machine valid fp src path base pre.toCalleePre inside
    (sites := decoderSaves) (by decide) decoderPushes decoderAllocate
  obtain ⟨t,state⟩ := P256.Proofs.Sec1.Decode.prologue pre
  exact ⟨atRow,t,path.trans state.execution,state⟩

include image key v rc ep call machine valid fp src in
theorem affinePrologue {j s live bytes} (path : Advances (returnBoundary initial) j initial s)
    (base : BodyAt w key v j 0x1100d0 live) (pre : P256.Proofs.Sec1.AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a) :
    BodyAt w key v (j+7) 0x1100e1 GuardOp.live ∧
      ∃ t, Advances (returnBoundary initial) (j+7) initial t ∧ P256.Proofs.Sec1.Affine.SavedEntry s t (returnBoundary initial) := by
  have atRow := prologue image key v rc ep call machine valid fp src path base pre.toCalleePre inside
    (sites := affineSaves) (by decide) affinePushes affineAllocate
  obtain ⟨t,state⟩ := P256.Proofs.Sec1.Affine.prologue pre
  exact ⟨atRow,t,path.trans state.execution,state⟩

include image key v rc ep call machine valid fp src in
theorem serializerPrologue {j s live} (path : Advances (returnBoundary initial) j initial s)
    (base : BodyAt w key v j 0x110d70 live) (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a) :
    BodyAt w key v (j+7) 0x110d81 GuardOp.live ∧
      ∃ t, Advances (returnBoundary initial) (j+7) initial t ∧ ScalarFrame.FrameState s t 65 328 312 ∧ t.RIP = 0x110d81 ∧ t.external = saveMemory s ∧
        AgreesExcept (saveFrame s ++ [.flags]) s t := by
  have atRow := prologue image key v rc ep call machine valid fp src path base pre inside
    (sites := serializerSaves) (by decide) serializerPushes serializerAllocate
  obtain ⟨t,ran,state⟩ := P256.Proofs.Sec1Serialize.frame_entry pre
  exact ⟨atRow,t,path.trans ran,state⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
