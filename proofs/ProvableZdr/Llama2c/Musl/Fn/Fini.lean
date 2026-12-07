import ProvableZdr.Llama2c.Musl.Fn.Init
import ProvableZdr.Llama2c.Img.Evals536

namespace ProvableZdr.Llama2c
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs.VM Img

set_option maxRecDepth 12000 in
theorem func_fini : image.func "_fini" = some (Fn._fini.ir place__fini) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn._fini.fn, place__fini⟩)
    (i := entries.findIdx (fun e => e.fn.name == "_fini")) rfl

/-- The linked finalizer has the same ABI and one stack write as _init. -/
theorem fini_within : SatisfiesWithin image "_fini" initSpec (fun _ => 3) := by
  apply pushPopRet_within func_fini (body:=Fn._fini.b0 place__fini) rfl (by decide)
  intro v m
  rw [Fn._fini.b0_eval,Fn._init.b0_eval]

end ProvableZdr.Llama2c
