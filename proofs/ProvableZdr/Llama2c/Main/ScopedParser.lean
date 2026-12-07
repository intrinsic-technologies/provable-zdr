import X86Proofs.VM.Preserve
import ProvableZdr.Llama2c.Main.ScopedLeaf
import ProvableZdr.Llama2c.Musl.Fn.Strlen

namespace ProvableZdr.Llama2c.Main
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The functions executed between the flag test and its selected handler. -/
abbrev flagFns : List Sym := ["main","strlen"]

namespace ScopedLeaf

set_option maxRecDepth 8192

/-- Every strlen block in the linked image returns or takes a local edge. -/
theorem strlen : TableOk "strlen" := by
  intro F i body lookup hit
  have fixed : Img.image.func "strlen"=some (Img.Fn.strlen.ir Img.place_strlen) :=
    Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.strlen.fn,Img.place_strlen⟩)
      (i:=Img.entries.findIdx (fun e => e.fn.name=="strlen")) rfl
  cases Option.some.inj (lookup.symm.trans fixed)
  exact Table.all_get? (p:=checked) (t:=Img.Fn.strlen.blockTable Img.place_strlen) rfl hit

/-- Every atoi block in the linked image returns or takes a local edge. -/
theorem atoi : TableOk "atoi" := by
  intro F i body lookup hit
  have fixed : Img.image.func "atoi"=some (Img.Fn.atoi.ir Img.place_atoi) :=
    Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.atoi.fn,Img.place_atoi⟩)
      (i:=Img.entries.findIdx (fun e => e.fn.name=="atoi")) rfl
  cases Option.some.inj (lookup.symm.trans fixed)
  exact Table.all_get? (p:=checked) (t:=Img.Fn.atoi.blockTable Img.place_atoi) rfl hit

end ScopedLeaf
end ProvableZdr.Llama2c.Main
