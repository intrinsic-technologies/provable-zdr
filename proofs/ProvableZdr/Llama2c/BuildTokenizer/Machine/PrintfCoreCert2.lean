import ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintfCoreCert1

/-! Slice 2 of `printf_core` certification: blocks `144..215` and instructions `540..809`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace DiagCheck

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

diag_certify_range printf_core 144 216

private theorem decodes2a : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (540 + i.val) := by
  unfold DecodeOK; shutdown_decoder

private theorem decodes2b : ∀ i : Fin 135, DecodeOK Fn.printf_core.fn place_printf_core (675 + i.val) := by
  unfold DecodeOK; shutdown_decoder

theorem printf_core_decodes2 : ∀ i : Fin 270, DecodeOK Fn.printf_core.fn place_printf_core (540 + i.val) :=
  decodeRange_append decodes2a decodes2b

end ProvableZdr.Llama2c.BuildTokenizer.Machine.PrintRegion
