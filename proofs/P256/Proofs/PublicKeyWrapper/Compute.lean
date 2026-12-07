import P256.Proofs.PublicKeyWrapper.Compute.Call
import P256.Proofs.PublicKeyWrapper.Compute.Serialize
import P256.Proofs.PublicKeyWrapper.Compute.Tag
import P256.Proofs.PublicKeyWrapper.Compute.MovesRun
import P256.Proofs.PublicKeyWrapper.Model

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Compute

theorem compute_correct [bindings : Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (entry : DecoderEntry initial s input) :
    ∃ t, Serialized initial t input := by
  have outside := outer_boundary call hm hb
  obtain ⟨size, positive, bound⟩ := (arguments_iff input).mp call.argumentsValid
  obtain ⟨u,stateU,ripU,naturalU⟩ := tag_branch call entry outside
  have limbs := naturalU.memLoad_limb
  have domainBound : Operations.domain.n < 2^256 := by decide +kernel
  obtain ⟨v,stateV,ripV,srcV,dstV,savedV,natural⟩ := prepare_scalar call stateU outside ripU
    (Nat.lt_trans bound domainBound) limbs
  obtain ⟨w,stateW,ripW,savedW,affine⟩ := point_call call stateV outside ripV srcV dstV savedV natural
  obtain ⟨x,stateX,ripX,srcX,dstX,rdxX,affineX⟩ := prepare_serializer call stateW outside ripW savedW affine
  obtain ⟨y,stateY,ripY,bytes⟩ := serialize_call call stateX outside ripX srcX dstX rdxX affineX
  exact ⟨y, stateY, ripY, (PublicPoint.publicKeyOfSecret_encoding input positive bound) ▸ bytes⟩

end P256.Proofs.PublicKeyWrapper
