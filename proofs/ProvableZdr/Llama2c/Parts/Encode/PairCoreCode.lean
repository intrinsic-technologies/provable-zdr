import ProvableZdr.Llama2c.Parts.Encode.PairCoreCode.Region

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

namespace PairCoreCode

open X86Proofs.VM

private noncomputable abbrev coreEntry : Entry KernelData :=
  ⟨Img.Fn.printf_core.fn, Img.place_printf_core⟩

private theorem coreLookup : Img.image.entry "printf_core" = some coreEntry := rfl

private theorem coreOffsets : ordinaryOffsets coreEntry = true := by
  decide +kernel

/-- The tokenizer region checks every block in the core, including all
blocks selected by the chat reachability predicate. -/
theorem core : Code ["printf_core"] :=
  regionCode (R := Llama2c.BuildTokenizer.Machine.PrintRegion.region) (by decide) coreLookup coreOffsets

end PairCoreCode

/-- Certify the reachable printf_core block bodies and represented instruction observations. -/
theorem pairCoreCode : Code ["printf_core"] := PairCoreCode.core

end ProvableZdr.Llama2c.Parts.Encode
