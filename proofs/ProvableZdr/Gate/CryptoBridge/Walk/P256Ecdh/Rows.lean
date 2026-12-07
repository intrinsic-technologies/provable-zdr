import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.WrapperEntry
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Dh
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.WrapperReturn
import ProvableZdr.Gate.CryptoBridge.Walk.ReturnPrefix
import ProvableZdr.Gate.Proof.Crypto.KeySchedule

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Rows for the P-256 ECDH wrapper on the selected RAM, through its first return. -/
theorem ecdhKeyRows
    (decodeRows : EcdhScalarRows) (selectRows : EcdhScalarSelectRows) (eqRows : EcdhScalarZeroRows)
    (affineRows : UncompressedAffineRows) (fieldSelect : EcdhFieldSelectRows) (pointAdd : EcdhPointAddRows)
    (radix : EcdhRadixRows) (loopRows : ProjectiveLoopRows) (inverse : EcdhInverseRows)
    (mul : EcdhFieldMulRows) (fromMont : EcdhFromMontgomeryRows) : KeyRowsFor .ecdh table := by
  apply KeyRowsFor.ofReturnPrefix (w := .ecdh) (by decide)
  intro args h e ret outer initial v rc ep call entry _ obs machine valid fp
  obtain ⟨_,_,run⟩ := Proof.Crypto.ecdh.1 initial args machine valid
  obtain ⟨_,_,cursor⟩ := keyCursorAtCall .ecdh args (by decide) v rc ep call machine valid fp run
  obtain ⟨tick,addr,peer,s,c,decoded,toS,frame,three,entered,atC⟩ :=
    ecdh_wrapper_entry decodeRows selectRows eqRows affineRows v rc ep call machine valid obs fp cursor entry
  obtain ⟨k,u,cu,result,bytes,atU⟩ := ecdh_dh_run fieldSelect pointAdd radix loopRows inverse mul fromMont
    v rc ep call machine valid fp cursor atC (toS.trans three) entered.pre entered.rsp entered.input entered.peer
    entered.output entered.scalar entered.affine (fun a ha => entered.agrees.grow a (frame.2.2.2.2.1 a ha))
  rw [entered.ret] at atU
  obtain ⟨final,returned,rows⟩ := ecdh_wrapper_return v rc ep call machine valid fp cursor toS frame decoded
    three entered cu result bytes atU
  exact ⟨tick+3+k+61,final,GuardOp.live,returned,rows⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
