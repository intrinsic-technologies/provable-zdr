import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreCert5

/-! Slice 6 of `printf_core` certification: blocks `432..503` and instructions `1620..1889`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_range printf_core 432 504

private theorem decodes6a : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (1620 + i.val) := by
  unfold DecodeOK; shutdown_decoder

private theorem decodes6b : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (1755 + i.val) := by
  unfold DecodeOK; shutdown_decoder

theorem printf_core_decodes6 : ∀ i : Fin 270, DecodeOK Fn.printf_core.fn place_printf_core (1620 + i.val) :=
  decodeRange_append decodes6a decodes6b

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
