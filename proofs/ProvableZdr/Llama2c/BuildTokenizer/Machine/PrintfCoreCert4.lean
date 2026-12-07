import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreCert3

/-! Slice 4 of `printf_core` certification: blocks `288..359` and instructions `1080..1349`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_range printf_core 288 360

private theorem decodes4a : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (1080 + i.val) := by
  unfold DecodeOK; shutdown_decoder

private theorem decodes4b : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (1215 + i.val) := by
  unfold DecodeOK; shutdown_decoder

theorem printf_core_decodes4 : ∀ i : Fin 270, DecodeOK Fn.printf_core.fn place_printf_core (1080 + i.val) :=
  decodeRange_append decodes4a decodes4b

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
