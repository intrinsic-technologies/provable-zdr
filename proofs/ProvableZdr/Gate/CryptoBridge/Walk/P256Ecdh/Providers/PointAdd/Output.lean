import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.CrossTerms
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Plain
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page00
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page01
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page02
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page03
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page04
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page05
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page06
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page07
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page08
import P256.Proofs.Ecdh.PointAdd.Output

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
/-- Execute the nine field calls and three copies writing the sum to the destination. -/
theorem pointAddOutput {tick t p q}
    (past : before ≤ tick) (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x105af0 (fun _ => False)) (frame : FrameState s t 96 920 632)
    (ip : t.RIP = 0x105af0) (combinations : CombinationsAt s t p q) (multiply : Sec1.FieldMultiplyRows) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧ P256At image v (tick+k) 0x105d6d (fun _ => False) ∧
      FrameState s u 96 920 632 ∧ u.RIP = 0x105d6d ∧ ProjectiveAt u (s.regValue .rdi) (p.add q) :=
  outputTracked (atPC := fun n addr => P256At image v (tick+n) addr (fun _ => False))
    pre frame ip combinations (by simpa using base)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_10381d segment_105af0 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_10389f segment_105b72 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldSubRows
      Call.Sites.call_1038af segment_105bf4 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_103923 segment_105c04 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_10396c segment_105c78 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_10397c segment_105cc1 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_1039bd segment_105cd1 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right multiply
      Call.Sites.call_1039d5 segment_105d12 (StackPush.register rfl rfl rfl) (by omega) path)
    (stageBinary image v rc ep call machine valid fp src enter pre inside left right fieldAdditionRows
      Call.Sites.call_1039e8 segment_105d2a (StackPush.register rfl rfl rfl) (by omega) path)
    (fun adv fr bx arrived => segmentPlain image v rc ep call machine valid fp src enter pre inside left right
      segment_105d3d (by omega) (by omega) (path.trans adv) arrived fr bx (fun h => absurd h (by decide)))

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
