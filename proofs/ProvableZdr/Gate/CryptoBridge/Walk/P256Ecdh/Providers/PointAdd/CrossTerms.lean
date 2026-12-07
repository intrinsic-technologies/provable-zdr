import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Products
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Stage
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Rows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page00
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page01
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page02
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page03
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page04
import ProvableZdr.Gate.CryptoBridge.Walk.FieldAddition
import P256.Proofs.Ecdh.PointAdd.CrossTerms.XY
import P256.Proofs.Ecdh.PointAdd.CrossTerms.YZ
import P256.Proofs.Ecdh.PointAdd.CrossTerms.XZ

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open P256.Proofs P256.Proofs.Projective.Add
attribute [local instance] bodyBindings

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (enter : Advances (returnBoundary initial) before initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (inside : ∀ a, (registerRegion s .rdi 96).Contains a ∨ (Stack.region s 920).Contains a → p256Owned w e a)
    (left : v.Covers (registerRegion s .rdi 96)) (right : v.Covers (registerRegion s .rsi 96))


include rc ep call machine valid fp src enter pre inside left right in
/-- Execute the fifteen field calls computing the XY, YZ and XZ cross terms. -/
theorem pointAddCrossTerms {tick t p q}
    (past : before ≤ tick) (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10531f (fun _ => False)) (frame : FrameState s t 96 920 632)
    (ip : t.RIP = 0x10531f) (products : ProductsAt s t p q) (multiply : Sec1.FieldMultiplyRows) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧ P256At image v (tick+k) 0x10573e (fun _ => False) ∧
      FrameState s u 96 920 632 ∧ u.RIP = 0x10573e ∧ CrossTermsAt s u p q := by
  obtain ⟨nXY,uXY,rXY,atXY,fXY,ipXY,pXY,xy⟩ := CrossTerms.xyTracked (atPC := fun n addr => P256At image v (tick+n) addr (fun _ => False))
    pre frame ip products (by simpa using base)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_10302b segment_10531f (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_10308c segment_105380 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_1030a2 segment_1053e1 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_103118 segment_1053f7 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldSubRows
      Call.Sites.call_10312b segment_10546d (StackPush.register rfl rfl rfl) (by omega) path)
  obtain ⟨nYZ,uYZ,rYZ,atYZ,fYZ,ipYZ,pYZ,xyNew,yz⟩ := CrossTerms.yzTracked (atPC := fun n addr => P256At image v ((tick+nXY)+n) addr (fun _ => False))
    pre fXY ipXY pXY xy (by simpa using atXY)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_10318d segment_105480 (StackPush.register rfl rfl rfl) (by omega) (path.trans rXY))
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_1031ef segment_1054e2 (StackPush.register rfl rfl rfl) (by omega) (path.trans rXY))
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_103205 segment_105544 (StackPush.register rfl rfl rfl) (by omega) (path.trans rXY))
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_10327e segment_10555a (StackPush.register rfl rfl rfl) (by omega) (path.trans rXY))
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldSubRows
      Call.Sites.call_103291 segment_1055d3 (StackPush.register rfl rfl rfl) (by omega) (path.trans rXY))
  obtain ⟨nXZ,uXZ,rXZ,atXZ,fXZ,ipXZ,values⟩ := CrossTerms.xzTracked (atPC := fun n addr => P256At image v ((tick+nXY+nYZ)+n) addr (fun _ => False))
    pre fYZ ipYZ pYZ xyNew yz (by simpa using atYZ)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_1032f2 segment_1055e6 (StackPush.register rfl rfl rfl) (by omega) ((path.trans rXY).trans rYZ))
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_103353 segment_105647 (StackPush.register rfl rfl rfl) (by omega) ((path.trans rXY).trans rYZ))
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_103369 segment_1056a8 (StackPush.register rfl rfl rfl) (by omega) ((path.trans rXY).trans rYZ))
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_1033d6 segment_1056be (StackPush.register rfl rfl rfl) (by omega) ((path.trans rXY).trans rYZ))
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldSubRows
      Call.Sites.call_1033e9 segment_10572b (StackPush.register rfl rfl rfl) (by omega) ((path.trans rXY).trans rYZ))
  exact ⟨_,uXZ,(rXY.trans rYZ).trans rXZ,by simpa only [Nat.add_assoc] using atXZ,fXZ,ipXZ,values⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
