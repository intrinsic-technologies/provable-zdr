import ProvableZdr.Llama2c.Musl.Libm.Contracts

namespace ProvableZdr.Llama2c.Musl.Libm.Frozen
open X86Proofs.VM Img

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem lookup_sqrtf :
    image.func "sqrtf" = some (Fn.sqrtf.ir (placement link "sqrtf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.sqrtf.fn, place_sqrtf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "sqrtf")) rfl

private theorem lookup_floor :
    image.func "floor" = some (Fn.floor.ir (placement link "floor")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.floor.fn, place_floor⟩)
    (i := entries.findIdx (fun e => e.fn.name == "floor")) rfl

private theorem lookup_roundf :
    image.func "roundf" = some (Fn.roundf.ir (placement link "roundf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.roundf.fn, place_roundf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "roundf")) rfl

private theorem lookup_scalbn :
    image.func "scalbn" = some (Fn.scalbn.ir (placement link "scalbn")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.scalbn.fn, place_scalbn⟩)
    (i := entries.findIdx (fun e => e.fn.name == "scalbn")) rfl

private theorem lookup_sincosf :
    image.func "sincosf" = some (Fn.sincosf.ir (placement link "sincosf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.sincosf.fn, place_sincosf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "sincosf")) rfl

private theorem lookup___sindf :
    image.func "__sindf" = some (Fn.__sindf.ir (placement link "__sindf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__sindf.fn, place___sindf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__sindf")) rfl

private theorem lookup___cosdf :
    image.func "__cosdf" = some (Fn.__cosdf.ir (placement link "__cosdf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__cosdf.fn, place___cosdf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__cosdf")) rfl

private theorem lookup___rem_pio2f :
    image.func "__rem_pio2f" = some (Fn.__rem_pio2f.ir (placement link "__rem_pio2f")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__rem_pio2f.fn, place___rem_pio2f⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__rem_pio2f")) rfl

private theorem lookup___math_xflowf :
    image.func "__math_xflowf" = some (Fn.__math_xflowf.ir (placement link "__math_xflowf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__math_xflowf.fn, place___math_xflowf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__math_xflowf")) rfl

private theorem lookup___math_oflowf :
    image.func "__math_oflowf" = some (Fn.__math_oflowf.ir (placement link "__math_oflowf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__math_oflowf.fn, place___math_oflowf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__math_oflowf")) rfl

private theorem lookup___math_uflowf :
    image.func "__math_uflowf" = some (Fn.__math_uflowf.ir (placement link "__math_uflowf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__math_uflowf.fn, place___math_uflowf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__math_uflowf")) rfl

private theorem lookup_expf :
    image.func "expf" = some (Fn.expf.ir (placement link "expf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.expf.fn, place_expf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "expf")) rfl

private theorem lookup___math_invalidf :
    image.func "__math_invalidf" = some (Fn.__math_invalidf.ir (placement link "__math_invalidf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__math_invalidf.fn, place___math_invalidf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__math_invalidf")) rfl

private theorem lookup_powf :
    image.func "powf" = some (Fn.powf.ir (placement link "powf")) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.powf.fn, place_powf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "powf")) rfl

theorem lookups : Lookups image link where
  sqrt := lookup_sqrtf
  floor := lookup_floor
  round := lookup_roundf
  scale := lookup_scalbn
  trig := ⟨lookup_sincosf, lookup___sindf, lookup___cosdf, lookup___rem_pio2f⟩
  exp := ⟨⟨lookup___math_xflowf, lookup___math_oflowf, lookup___math_uflowf⟩, lookup_expf⟩
  pow := ⟨⟨lookup___math_xflowf, lookup___math_oflowf, lookup___math_uflowf⟩,
    lookup___math_invalidf, lookup_powf⟩

/-- The concrete release libm field, with every frozen function lookup discharged. -/
theorem contracts (rest : Sym → PureSpec) :
    ∀ f ∈ ["sqrtf", "__sindf", "__cosdf", "expf", "floor", "roundf", "scalbn",
      "__rem_pio2f", "sincosf", "powf"], (specs image link rest f).holds image f :=
  Libm.contracts lookups rest

end ProvableZdr.Llama2c.Musl.Libm.Frozen
