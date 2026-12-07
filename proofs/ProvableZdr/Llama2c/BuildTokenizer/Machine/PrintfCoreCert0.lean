import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreSlice
import ProvableZdr.Llama2c.Img.Fn.printf_core

/-! Slice 0 of `printf_core` certification: blocks `0..71` and instructions `0..269`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_range printf_core 0 72

private theorem decodes0a : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (0 + i.val) := by
  unfold DecodeOK; shutdown_decoder

private theorem decodes0b : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (135 + i.val) := by
  unfold DecodeOK; shutdown_decoder

theorem printf_core_decodes0 : ∀ i : Fin 270, DecodeOK Fn.printf_core.fn place_printf_core (0 + i.val) :=
  decodeRange_append decodes0a decodes0b

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
