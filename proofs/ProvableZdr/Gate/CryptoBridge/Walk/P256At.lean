import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

abbrev p256Key {w : Wrapper} (image : (operation w).2.image = .p256) : (operation w).2.image ≠ .aesGcm :=
  fun eq => by simp [image] at eq

abbrev p256Owned (w : Wrapper) (e : Edge) :=
  w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat

abbrev P256At {w : Wrapper} (image : (operation w).2.image = .p256) {e : Edge} {r}
    (v : EntryView e.after r) (tick : Nat) (pc : BitVec 64) (live : StatusFlag → Prop := GuardOp.live) :=
  RegisterEffect.AtPC (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary r)
    v.watch r (runnerRAM v) e.after tick pc live

end ProvableZdr.Gate.CryptoBridge.P256Body
