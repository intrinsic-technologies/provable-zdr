import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreCert2

/-! Slice 3 of `printf_core` certification: blocks `216..287` and instructions `810..1079`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_range printf_core 216 288

private theorem decodes3a : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (810 + i.val) := by
  unfold DecodeOK; shutdown_decoder

private theorem decodes3b : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (945 + i.val) := by
  unfold DecodeOK; shutdown_decoder

theorem printf_core_decodes3 : ∀ i : Fin 270, DecodeOK Fn.printf_core.fn place_printf_core (810 + i.val) :=
  decodeRange_append decodes3a decodes3b

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
