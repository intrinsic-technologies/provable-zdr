import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Format
import ProvableZdr.Llama2c.Parts.Encode.PairSetupPath.PathTools
import ProvableZdr.Llama2c.Parts.Encode.PairSetupPath.Replay

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open X86Proofs.VM LinuxUserProofs.VM Img Musl.Fmt.Print Musl.Stdio in
/-- Follow sprintf wrapper setup and the dry pass to the emitting printf_core entry. -/
theorem pairSetupPath (core : Code ["printf_core"]) (helpers : Code formatNames) : FormatSetup := by
  intro c st _ h hst
  obtain ⟨d, vf, dry, inner, u, save, file, ready, mode, kept, copy, child, bp, mem, df, ent, n, _, steps⟩ :=
    PairSetupPath.setupWithin h []
  rw [Llama2c.Main.Restricted.enterFnEq (by decide)] at ent
  have ent' := ent
  obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some ent'
  refine ⟨d, vf, dry, inner, _, save, file, ready, mode, kept, copy, child, bp, mem, df, ?_,
    PairSetupPath.path_of_sprintf (PairSetupPath.combineCode core helpers) steps hst⟩
  rw [Thread.enterFn_stack (stack := Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc ::
    vsnprintfChildFrame :: sprintfChildFrame :: []), ent]
  rfl

end ProvableZdr.Llama2c.Parts.Encode
