import ProvableZdr.Mallocng.ScratchDepth.Interior.RegisterSymbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Tables.LibcFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.LibcFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeEntry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.LibcFree
open X86Proofs X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


/-- The linked `__libc_free` has the certified depths, entry maps and timer-local bodies. -/
theorem registered : Registered "__libc_free" := by
  register_symbol "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.instrs_from0 Fn.__libc_free.blocks_past Fn.__libc_free.instrs_b0
    Tables.LibcFree.checked, Locality.LibcFree.blocks, FreeEntry.libcFree

end ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.LibcFree
