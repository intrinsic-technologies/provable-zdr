import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineCoordinate
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.CanonicalRows
import P256.Proofs.Sec1.Affine.Uncompressed.Parse.Canonical

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Proofs.Program P256.Proofs.Sec1 P256.Proofs.Sec1.Affine
open P256.Proofs.Sec1.Affine.Uncompressed.Parse P256.Proofs.SecretKeyFromBytes.Scalar
open Standards.SECG.ECC.Encoding
attribute [local instance] bodyBindings

/-- Decode one coordinate and test its exact integer against the P-256 modulus
on all reached machines. The raw coordinate remains in the frame for conversion. -/
theorem affineCanonical (y : Bool) {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (read : v.Covers (registerRegion s .rsi 65)) (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (past : first ≤ j) (toT : Advances (returnBoundary initial) j initial t) (frame : Frame s t)
    (size : bytes.size = 65) (rip : t.RIP = if y then 0x110635 else 0x110820)
    (input : (if y then t.regValue .rsi else t.regValue .rbp) = s.regValue .rsi)
    (constants : y = false → t.regValue .r15 = 0xffffffff00000001 ∧ t.regValue .r12 = 0xffffffff ∧ t.regValue .r13 = 0)
    (base : BodyAt w key v j (if y then 0x110635 else 0x110820) live) :
    let count := 12+(if y then 37 else 33)
    let value := octetsToNat (bytes.extract (if y then 33 else 1) (if y then 65 else 33))
    ∃ u, Advances (returnBoundary initial) count t u ∧ Frame s u ∧ u.RIP = (if y then 0x110704 else 0x1108d8) ∧
      Nat256At u (stackPtr s-592) value ∧ (if y then u.regValue .r14 else u.regValue .rbp) =
        (if value < Operations.domain.p then 1 else 0) ∧
      (y = true → u.regValue .r15 = 0xffffffff00000001 ∧ u.regValue .r12 = 0xffffffff ∧ u.regValue .r13 = 0) ∧
      AgreesExcept (coordinateComponents y t) t u ∧
      BodyAt w key v (j+count) (if y then 0x110704 else 0x1108d8) (fun _ => False) := by
  intro count value
  obtain ⟨a,twelve,frameA,p12⟩ := affineCoordinate image key v rc ep call machine valid fp src entered pre read inside
    y past toT frame rip input base
  have loc : StackAt (w := w) (key := key) v s (j+12) (if y then 0x110671 else 0x11085c) live 760 :=
    ⟨p12,fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans twelve))
      exact frameA.rsp⟩
  have rows := affineCanonicalRows y image key v rc ep call machine valid fp src entered (by omega) pre inside loc
  obtain ⟨u,run,frameU,ipU,raw,test,kept,effect⟩ := canonical_correct_exact y pre frame size rip input constants
  exact ⟨u,run,frameU,ipU,raw,test,kept,effect,by simpa only [count,Nat.add_assoc] using rows.atPC⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
