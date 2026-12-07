import ProvableZdr.Llama2c.Parts.Encode.PairEmitPath.Replay

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

/-- Return the two-slot pair payload and FILE post through both in-memory writes. -/
theorem pairEmitPath (core : Code ["printf_core"]) (helpers : Code formatNames) (write : StringWrite) : FormatEmit := by
  -- The replay includes the concrete sn_write execution on the string FILE.
  clear write
  intro c call _ entry state df
  obtain ⟨o, run, abi, count, direction, file, bytes⟩ :=
    PairEmitPath.emitWithin entry state df
  exact ⟨o, abi, count, direction, file, bytes, fun _ _ stack ret =>
    PairEmitPath.path_of_emit (PairEmitPath.combineCode core helpers) run stack ret⟩

end ProvableZdr.Llama2c.Parts.Encode
