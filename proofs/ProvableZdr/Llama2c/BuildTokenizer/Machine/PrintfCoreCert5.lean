import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreCert4

/-! Slice 5 of `printf_core` certification: blocks `360..431` and instructions `1350..1619`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_range printf_core 360 432

private theorem decodes5a : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (1350 + i.val) := by
  unfold DecodeOK; shutdown_decoder

private theorem decodes5b : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (1485 + i.val) := by
  unfold DecodeOK; shutdown_decoder

theorem printf_core_decodes5 : ∀ i : Fin 270, DecodeOK Fn.printf_core.fn place_printf_core (1350 + i.val) :=
  decodeRange_append decodes5a decodes5b

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
