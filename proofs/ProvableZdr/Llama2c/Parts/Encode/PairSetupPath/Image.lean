import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Format
import ProvableZdr.Llama2c.Main.Restricted
import ProvableZdr.Llama2c.Basic.Direction.Frozen

/-! The symbol table of the setup path: printf_core and the string-formatting
wrappers and helpers. Every other function has no entry. -/

namespace ProvableZdr.Llama2c.Parts.Encode.PairSetupPath

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Parts.Chat.NativeEncode

abbrev allowedNames : List String := "printf_core" :: formatNames

noncomputable abbrev setupImage := Llama2c.Main.Restricted.image allowedNames

theorem passes : Basic.Direction.ImagePasses setupImage := by
  intro f F b body found block
  obtain ⟨e,he,rfl⟩ := Image.func_eq_some found
  change (if f ∈ allowedNames then Img.image.entry f else none) = some e at he
  split at he
  · exact Basic.Direction.frozen _ _ _ _ (Image.func_of_entry he) block
  · contradiction

end ProvableZdr.Llama2c.Parts.Encode.PairSetupPath
