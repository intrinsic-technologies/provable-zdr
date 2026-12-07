import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Img.Image

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
open X86Proofs.VM LinuxUser Img

/-- Every body registered to this physical symbol preserves the file-byte frame. -/
def SymbolWrites (f : Sym) : Prop :=
  ∀ {e}, Img.image.entry f = some e → ∀ b body, e.func.blocks b = some body → BodyKeeps body

theorem atEntry {f} (e : Entry KernelData) (found : Img.image.entry f = some e)
    (rules : ∀ b body, (e.fn.ir e.place).blocks b = some body → BodyKeeps body)
    {actual} (lookup : Img.image.entry f = some actual) :
    ∀ b body, actual.func.blocks b = some body → BodyKeeps body := by
  cases Option.some.inj (found.symm.trans lookup)
  exact rules

macro "registered_write" lookup:ident sym:str fn:ident place:ident rules:ident : tactic => `(tactic|
  exact atEntry ⟨$fn,$place⟩ (Image.ofList_entry (code := Img.code) namesNodup
    (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl) $rules $lookup)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms
