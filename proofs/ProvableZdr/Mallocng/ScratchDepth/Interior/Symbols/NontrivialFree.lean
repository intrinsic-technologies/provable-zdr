import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.NontrivialFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.NontrivialFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeEntry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.NontrivialFree
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


/-- The linked `nontrivial_free` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "nontrivial_free" := by
  register_symbol "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.instrs_from0 Fn.nontrivial_free.blocks_past Fn.nontrivial_free.instrs_b0
    Tables.NontrivialFree.checked, Locality.NontrivialFree.blocks, FreeEntry.nontrivialFree

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.NontrivialFree
