import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.GetMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.GetMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeEntry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.GetMeta
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


/-- The linked `get_meta` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "get_meta" := by
  register_symbol "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.instrs_from0 Fn.get_meta.blocks_past Fn.get_meta.instrs_b0
    Tables.GetMeta.checked, Locality.GetMeta.blocks, FreeEntry.getMeta

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.GetMeta
