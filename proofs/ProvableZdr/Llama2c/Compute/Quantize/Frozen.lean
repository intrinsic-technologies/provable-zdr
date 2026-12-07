import ProvableZdr.Llama2c.Compute.Quantize
import ProvableZdr.Llama2c.Img.Image

namespace ProvableZdr.Llama2c.Compute.Quantize.Frozen
open X86Proofs.VM LinuxUserProofs.VM Img

private theorem quantizeLookup : image.func "quantize" = some (Fn.quantize.ir place_quantize) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.quantize.fn,place_quantize⟩)
    (i := entries.findIdx (fun e => e.fn.name == "quantize")) rfl

private theorem roundLookup : image.func "roundf" = some (Fn.roundf.ir (Musl.Libm.placement place_quantize.sym "roundf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.roundf.fn,place_roundf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "roundf")) rfl

/-- Both RIP-relative accesses resolve to the release GS object at 0x417324. -/
theorem gsAddress : place_quantize.pc Fn.quantize.code 10 + 6 +
    (place_quantize.rel32 Fn.quantize.code 0).signExtend 64 = (0x417324 : BitVec 64) ∧
    groupSize place_quantize = 0x417324 := by constructor <;> rfl

theorem contract : SatisfiesWithin image "quantize" (spec image.code place_quantize) bound :=
  within quantizeLookup roundLookup (gsAddress.1.trans gsAddress.2.symm)

end ProvableZdr.Llama2c.Compute.Quantize.Frozen
