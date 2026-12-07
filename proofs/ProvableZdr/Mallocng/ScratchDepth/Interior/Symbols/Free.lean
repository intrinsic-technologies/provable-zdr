import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.Free
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Free
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeEntry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Free
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


/-- The linked `free` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "free" := by
  register_symbol "free" Fn.free.fn place_free Fn.free.instrs_from0 Fn.free.blocks_past Fn.free.instrs_b0
    Tables.Free.checked, Locality.Free.blocks, FreeEntry.free

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Free
