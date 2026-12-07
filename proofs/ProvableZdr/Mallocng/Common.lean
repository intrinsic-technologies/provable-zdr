import ProvableZdr.Llama2c.Basic.Common

/-!
# The heap proofs' lookups in the shared image

The heap contracts run on the shared image `ProvableZdr.Llama2c.Img` (all 176 functions of `runq`,).
 The image-independent vocabulary (`Call`, `word`,
`Keep`, `KeptBytes`, `ExecWithin`, `SatisfiesWithin`, `StepsLe`) and level 1 (`ProvableZdr.Llama2c.refines`)
are `ProvableZdr.Llama2c.Basic.Common`'s; this module adds the lookups of the mallocng functions.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 8192 in
theorem func_get_meta : image.func "get_meta" = some (Fn.get_meta.ir place_get_meta) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.get_meta.fn, place_get_meta⟩)
    (i := entries.findIdx (fun e => e.fn.name == "get_meta")) rfl

set_option maxRecDepth 8192 in
theorem func_nontrivial_free :
    image.func "nontrivial_free" = some (Fn.nontrivial_free.ir place_nontrivial_free) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.nontrivial_free.fn, place_nontrivial_free⟩)
    (i := entries.findIdx (fun e => e.fn.name == "nontrivial_free")) rfl

set_option maxRecDepth 8192 in
theorem func_allzerop :
    image.func "__malloc_allzerop" = some (Fn.__malloc_allzerop.ir place___malloc_allzerop) :=
  Image.ofList_func (code := code) namesNodup
    (e := ⟨Fn.__malloc_allzerop.fn, place___malloc_allzerop⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__malloc_allzerop")) rfl

end ProvableZdr.Mallocng
