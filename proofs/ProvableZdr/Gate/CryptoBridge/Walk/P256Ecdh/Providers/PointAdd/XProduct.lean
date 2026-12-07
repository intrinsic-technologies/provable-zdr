import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.FirstMultiply
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.FieldCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEquation
import P256.Proofs.Ecdh.PointAdd.XSetup

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field P256.Proofs.Projective.Add
attribute [local instance] bodyBindings

/-- Return from the first field multiply with the X product in its stack slot.
The selected-RAM cursor uses the exact count supplied by the nested provider. -/
theorem pointAddXProduct {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret outer initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (start : P256At image v tick 0x1051f0 (fun _ => False))
    (containsStack : ∀ a, (Stack.region s 920).Contains a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a)
    (leftRead : v.Covers (registerRegion s .rdi 96)) (rightRead : v.Covers (registerRegion s .rsi 96))
    {left right : P256.Proofs.Projective} (lhs : ProjectiveAt s (s.regValue .rdi) left)
    (rhs : ProjectiveAt s (s.regValue .rsi) right) (multiply : Sec1.FieldMultiplyRows) :
    ∃ n u, Advances (returnBoundary initial) n s u ∧ P256At image v (tick+n) 0x105261 (fun _ => False) ∧
      FrameState s u 96 920 632 ∧ u.RIP = 0x105261 ∧ ProjectiveAt u (s.regValue .rdi) left ∧
      ProjectiveAt u (s.regValue .rsi) right ∧ u.regValue .rbx = s.regValue .rdi ∧ u.regValue .r14 = s.regValue .rsi ∧
      MontgomeryAt u (stackPtr s-560) (values left right).xx := by
  have site := pointAddFirstMultiplySite image v rc ep call machine valid fp cursor path pre start containsStack leftRead rightRead
  obtain ⟨a,nine,entry⟩ := pointAddEntryExact pre
  obtain ⟨t,setup,frame,ip,lt,rt,bx,r14,si,dx,di,x,y⟩ := xSetupTimed pre lhs rhs entry
  have toCall := nine.trans setup
  obtain ⟨n,u,steps,after,frameU,ipU,value,saved,_,work⟩ := binaryFieldCall image v rc ep call machine valid fp cursor
    path pre containsStack multiply Call.Sites.call_102f0c (by omega) (path.trans toCall) frame site
    (StackPush.register rfl rfl rfl) ip si dx di x y
  have lp := Copy.point_of_stack pre .rdi (Or.inl rfl) (Copy.work_stack_frame pre work) lt
  have rp := Copy.point_of_stack pre .rsi (Or.inr rfl) (Copy.work_stack_frame pre work) rt
  exact ⟨28+n,u,toCall.trans steps,by have row := after; simp only [Nat.reduceAdd, Nat.add_assoc] at row; exact row,
    frameU,ipU,lp,rp,(saved .rbx (by simp)).trans bx,(saved .r14 (by simp)).trans r14,value⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
