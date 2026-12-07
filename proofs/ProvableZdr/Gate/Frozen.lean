import Prelude.Bytes.Include

namespace ProvableZdr.Gate
def releaseElf : Prelude.Bytes.Chunked := include_chunked_bytes "../../program/zdr-gate.elf"

/-- Executable PT_LOAD #3, also extracted by the generator from this ELF. -/
def gateText := releaseElf.extract 0x23000 (0x23000 + 0x698f)

end ProvableZdr.Gate
