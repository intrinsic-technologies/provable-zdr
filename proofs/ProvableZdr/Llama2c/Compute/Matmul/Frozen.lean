import ProvableZdr.Llama2c.Compute.Matmul
import ProvableZdr.Llama2c.Img.Image

namespace ProvableZdr.Llama2c.Compute.Matmul.Frozen
open X86Proofs.VM LinuxUserProofs.VM Img

private theorem matmulLookup : image.func "matmul" = some (Fn.matmul.ir place_matmul) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.matmul.fn,place_matmul⟩)
    (i := entries.findIdx (fun e => e.fn.name == "matmul")) rfl

theorem gsAddress : groupSize place_matmul = (0x417324 : BitVec 64) := rfl

theorem contract : SatisfiesWithin image "matmul" (spec image.code place_matmul) bound :=
  within matmulLookup

end ProvableZdr.Llama2c.Compute.Matmul.Frozen
