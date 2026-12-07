import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.XProduct
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.After
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Page00
import P256.Proofs.Ecdh.PointAdd.YProduct
import P256.Proofs.Ecdh.PointAdd.ZProduct

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field P256.Proofs.Projective.Add
attribute [local instance] bodyBindings

/-- The first three multiplications produce XX, YY and ZZ on the projective stack. -/
theorem pointAddProducts {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret outer initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (start : P256At image v tick 0x1051f0 (fun _ => False))
    (inside : ∀ a, (registerRegion s .rdi 96).Contains a ∨ (Stack.region s 920).Contains a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a)
    (leftRead : v.Covers (registerRegion s .rdi 96)) (rightRead : v.Covers (registerRegion s .rsi 96))
    {left right : P256.Proofs.Projective} (lhs : ProjectiveAt s (s.regValue .rdi) left)
    (rhs : ProjectiveAt s (s.regValue .rsi) right) (multiply : Sec1.FieldMultiplyRows) :
    ∃ n u, Advances (returnBoundary initial) n s u ∧ P256At image v (tick+n) 0x10531f (fun _ => False) ∧
      FrameState s u 96 920 632 ∧ u.RIP = 0x10531f ∧ ProductsAt s u left right := by
  obtain ⟨nx,a,runX,atX,fx,ipx,lx,rx,bx,r14x,xx⟩ := pointAddXProduct image v rc ep call machine valid fp
    cursor path pre start (fun address hit => inside address (.inr hit)) leftRead rightRead lhs rhs multiply
  obtain ⟨ny,b,runY,atY,fy,ipy,ly,ry,byReg,r14y,xx',yy⟩ := yProductTracked pre fx ipx lx rx bx r14x xx
    (atStep := fun n _ => P256At image v (tick+nx+n)
      (P256.Spec.Program.Extracted.textAddress+BitVec.ofNat 64 Call.Sites.call_102f6b.codeOffset+5) (fun _ => False))
    (by
      intro x y
      exact segmentBinaryAfter image v rc ep call machine valid fp cursor path pre inside leftRead rightRead multiply
          Call.Sites.call_102f6b segment_105261 (StackPush.register rfl rfl rfl) (by omega) (path.trans runX)
          atX fx bx (fun _ => r14x))
  obtain ⟨nz,u,runZ,atZ,fz,ipz,products⟩ := zProductTracked pre fy ipy ly ry byReg r14y xx' yy
    (atStep := fun n _ => P256At image v (tick+nx+ny+n)
      (P256.Spec.Program.Extracted.textAddress+BitVec.ofNat 64 Call.Sites.call_102fca.codeOffset+5) (fun _ => False))
    (by
      intro x y
      exact segmentBinaryAfter image v rc ep call machine valid fp cursor path pre inside leftRead rightRead multiply
          Call.Sites.call_102fca segment_1052c0 (StackPush.register rfl rfl rfl) (by omega) ((path.trans runX).trans runY)
          atY fy byReg (fun _ => r14y))
  exact ⟨nx+ny+nz,u,(runX.trans runY).trans runZ,by have row := atZ; simp only [Nat.add_assoc] at row ⊢; exact row,fz,ipz,products⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
