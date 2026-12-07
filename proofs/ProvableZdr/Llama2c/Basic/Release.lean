import ProvableZdr.Spec.Llama2c.TtyLaunch

namespace ProvableZdr.Llama2c

/-- The engine bytes, `program/runq.elf`. -/
def elfBytes : Prelude.Bytes.Chunked := include_chunked_bytes "../../../program/runq.elf"

end ProvableZdr.Llama2c
