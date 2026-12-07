import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerEntry
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerConversion
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerEncoding
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerInitialize
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerSelection
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerFinish
import P256.Proofs.Sec1Serialize.Composition

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Proofs.Program P256.Proofs.Sec1Serialize
attribute [local instance] bodyBindings

/-- The serializer at 0x110d70 returns the caller's output pointer and writes
the 65-byte SEC1 representation for both affine points and infinity. -/
theorem serializerRows : SerializerRows := by
  intro point w image args h e ret state initial f g n m j s v
  dsimp only
  intro rc ep call machine valid fp src entered base hp reads inside
  obtain ⟨pre,input,mode⟩ := hp
  have key : (operation w).2.image ≠ .aesGcm := fun ha => by simp [image] at ha
  have stack := fun a hit => inside a (.inr hit)
  have read := reads (registerRegion s .rsi 72) (by simp)
  obtain ⟨t,nine,frame,ip,si,r14,di,compressed,atT⟩ :=
    Sec1.serializerEntry image key v rc ep call machine valid fp src entered base pre mode stack
  have toT := entered.trans nine
  have inputT := affine_at_of_frame pre frame input
  have finish (x y : Nat) (infinity : Bool)
      (mx : P256.Proofs.Field.MontgomeryAt t (s.regValue .rsi) x)
      (my : P256.Proofs.Field.MontgomeryAt t (s.regValue .rsi+32) y)
      (flag : s.external[s.regValue .rsi+64]? = some (if infinity then 1 else 0)) :
      ∃ count u, Advances (returnBoundary initial) count s u ∧ CalleeResult s u (returnBoundary initial) 65 328 ∧
        (u.regValue .rax = s.regValue .rdi ∧ (registerRegion s .rdi 65).HasBytes u.external
          (selectionBytes infinity (Points.encode (.affine x y)))) ∧
        Sec1.BodyAt w key v (j+count) (returnBoundary s).rip (fun _ => False) := by
    obtain ⟨a,conversion,fa,ia,values,da,ca,saved,atA⟩ := Sec1.serializerCoordinates image key v rc ep call machine valid fp src
      entered pre read (by omega) toT stack frame ip mx my si r14 di compressed atT
    have fromS := nine.trans conversion
    have toA := entered.trans fromS
    obtain ⟨b,encoding,encoded,atB⟩ := Sec1.serializerEncoding image key v rc ep call machine valid fp src entered
      (by omega) toA pre stack fa ia values mx.1 my.1 da ca saved
      ((input_byte pre fa (i := 64) (by decide)).trans flag) ⟨_,fromS⟩ atA
    have toB := toA.trans encoding
    obtain ⟨c,clear,initialized,atC⟩ := Sec1.serializerInitialize image key v rc ep call machine valid fp src entered
      (by omega) toB pre read stack encoded atB
    have toC := toB.trans clear
    obtain ⟨d,selection,selected,atD⟩ := Sec1.serializerSelection image key v rc ep call machine valid fp src entered
      (by omega) toC pre stack initialized atC
    obtain ⟨n,u,retU,raw,ax,bytes,atU⟩ := Sec1.serializerFinish image key v rc ep call machine valid fp src entered
      (by omega) (toC.trans selection) pre inside selected atD
    exact ⟨_,u,(((fromS.trans encoding).trans clear).trans selection).trans retU,raw,⟨ax,bytes⟩,by
      simpa only [Nat.add_assoc] using atU⟩
  cases point with
  | infinity => exact finish 0 0 true inputT.1 inputT.2.1 input.2.2
  | affine x y => exact finish x y false inputT.1 inputT.2.1 input.2.2

end ProvableZdr.Gate.CryptoBridge.P256Body
