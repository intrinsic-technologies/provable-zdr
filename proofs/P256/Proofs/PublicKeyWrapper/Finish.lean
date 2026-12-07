import P256.Proofs.PublicKeyWrapper.Finish.Tag
import P256.Proofs.PublicKeyWrapper.Finish.Copy
import P256.Proofs.PublicKeyWrapper.Finish.Tail

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem finish_correct [bindings : Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (serialized : Serialized initial s input) : Result initial input := by
  obtain ⟨t,state,rip,dst,src,count,length,memory⟩ := Finish.tag_correct hb hm call serialized
  have bytes : (MemoryRegion.mk (stackPtr initial-344).toNat 65).HasBytes t.external
      (Keys.publicKeyOfSecret #[input]) := by rw [memory]; exact serialized.bytes
  obtain ⟨u,copied⟩ := Finish.copy_correct call state (outer_boundary call hm hb)
    rip src dst count length bytes
  exact Finish.tail_correct hb hm call copied

end P256.Proofs.PublicKeyWrapper
