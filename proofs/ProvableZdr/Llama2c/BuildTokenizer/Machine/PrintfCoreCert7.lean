import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreCert6

/-! Slice 7 of `printf_core` certification: blocks `504..571` and instructions `1890..2165`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_range printf_core 504 572

private theorem decodes7a : ∀ i : Fin 138, DecodeOK Fn.printf_core.fn place_printf_core (1890 + i.val) := by
  unfold DecodeOK; shutdown_decoder

private theorem decodes7b : ∀ i : Fin 138, DecodeOK Fn.printf_core.fn place_printf_core (2028 + i.val) := by
  unfold DecodeOK; shutdown_decoder

theorem printf_core_decodes7 : ∀ i : Fin 276, DecodeOK Fn.printf_core.fn place_printf_core (1890 + i.val) :=
  decodeRange_append decodes7a decodes7b

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
