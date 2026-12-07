import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.CrossTerms
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page00
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page01
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page02
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page03
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page04
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page05
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page06
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page07
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page08
import P256.Proofs.Ecdh.PointAdd.Combinations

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
/-- Execute the sixteen field calls forming the linear combinations. -/
theorem pointAddCombinations {tick t p q}
    (past : before ≤ tick) (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10573e (fun _ => False)) (frame : FrameState s t 96 920 632)
    (ip : t.RIP = 0x10573e) (cross : CrossTermsAt s t p q) (multiply : Sec1.FieldMultiplyRows) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧ P256At image v (tick+k) 0x105af0 (fun _ => False) ∧
      FrameState s u 96 920 632 ∧ u.RIP = 0x105af0 ∧ CombinationsAt s u p q :=
  combinationsTracked (atPC := fun n addr => P256At image v (tick+n) addr (fun _ => False))
    pre frame ip cross (by simpa using base)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_10346a segment_10573e (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldSubRows
      Call.Sites.call_1034b6 segment_1057bf (StackPush.register rfl rfl rfl) (by omega) path)
    (stageDouble image v rc ep call machine valid fp src enter pre inside left right
      Call.Sites.call_1034c6 segment_10580b (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_103512 segment_10581b (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldSubRows
      Call.Sites.call_103591 segment_105867 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_1035a9 segment_1058e6 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageDouble image v rc ep call machine valid fp src enter pre inside left right
      Call.Sites.call_1035b9 segment_1058fe (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_1035fc segment_10590e (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_10364b segment_105951 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_1036c1 segment_1059a0 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldSubRows
      Call.Sites.call_1036d7 segment_105a16 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageDouble image v rc ep call machine valid fp src enter pre inside left right
      Call.Sites.call_1036e7 segment_105a2c (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_103733 segment_105a3c (StackPush.register rfl rfl rfl) (by omega) path)
    (stageDouble image v rc ep call machine valid fp src enter pre inside left right
      Call.Sites.call_103745 segment_105a88 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_103785 segment_105a9a (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldSubRows
      Call.Sites.call_10379b segment_105ada (StackPush.register rfl rfl rfl) (by omega) path)

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
