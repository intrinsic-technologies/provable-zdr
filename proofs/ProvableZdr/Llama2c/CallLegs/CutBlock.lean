import ProvableZdr.Llama2c.Game.Cuts
import ProvableZdr.Llama2c.Img.Image

namespace ProvableZdr.Llama2c.Composition

open X86Proofs.VM X86Proofs.Lift X86Proofs X86

/-- The lifted function and block that resume this part of the route. At the ELF entry
    the same address also names main's trailing block; execution begins in `_start`. -/
def Cut.block : Cut → Sym × Nat
  | .elf => ("_start", 0)
  | .main => ("main", 0)
  | .parsed => ("main", 12)
  | .checkpoint => ("read_checkpoint", 0)
  | .weights => ("memory_map_weights", 0)
  | .weightsBack => ("read_checkpoint", 22)
  | .checkpointBack => ("build_transformer", 1)
  | .state => ("malloc_run_state", 0)
  | .transformerBack => ("main", 17)
  | .tokenizer => ("build_tokenizer", 0)
  | .tokenizerBack => ("main", 20)
  | .sampler => ("malloc", 0)
  | .samplerBack => ("main", 21)
  | .chat => ("chat", 0)
  | .chatBack => ("main", 26)
  | .freeSampler => ("free", 0)
  | .samplerFreed => ("main", 28)
  | .freeTokenizer => ("free_tokenizer", 0)
  | .tokenizerFreed => ("main", 29)
  | .freeTransformer => ("free_transformer", 0)
  | .transformerFreed => ("main", 30)
  | .mainBack => ("libc_start_main_stage2", 2)
  | .exit => ("exit", 0)

end ProvableZdr.Llama2c.Composition
