import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreCert0

/-! Slice 1 of `printf_core` certification: blocks `72..143` and instructions `270..539`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_range printf_core 72 144

private theorem decodes1a : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (270 + i.val) := by
  unfold DecodeOK; shutdown_decoder

private theorem decodes1b : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (405 + i.val) := by
  unfold DecodeOK; shutdown_decoder

theorem printf_core_decodes1 : ∀ i : Fin 270, DecodeOK Fn.printf_core.fn place_printf_core (270 + i.val) :=
  decodeRange_append decodes1a decodes1b

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
