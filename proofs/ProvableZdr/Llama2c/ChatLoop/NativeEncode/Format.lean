import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path

namespace ProvableZdr.Llama2c.Parts.Chat.NativeEncode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Llama2c.BuildTokenizer.Encode
open NativePrompt (Leg)

open Img Musl.Fmt Musl.Fmt.Print Musl.Stdio

def formatNames := ["sprintf", "vsprintf", "vsnprintf", "vfprintf", "__towrite", "__fwritex",
  "pad.part.0", "pop_arg", "strnlen", "memchr", "memset", "sn_write", "memcpy"]

/-- The public variadic wrappers and the dry pass enter the emitting printf_core
    with the temporary FILE and the continuation used by snVfReturn. -/
def FormatSetup : Prop :=
  ∀ {c : PrintCall} (st : Frames), c.format = .pair → SprintfEntry c → ChatStack st →
    ∃ d vf dry core u,
      SprintfChild c.toCall (stringBase c) d ∧
      SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) vf ∧
      StringFileReady vf.mem (stringBase c) (word c.args 7) ∧
      StringMode vf (stringBase c) dry ∧ KeptBytes vf.mem dry [(stringBase c,808)] ∧
      SnDryCopy vf (stringBase c) dry ∧ Vfprintf.CoreChild vf core (Vfprintf.stream vf) ∧
      word core.args 5 = 0 ∧ core.mem = Vfprintf.freshMem .temporary vf dry ∧ core.args[22] = c.args[22] ∧
      Thread.enterFn image "printf_core" core.args core.mem
        (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc :: vsnprintfChildFrame :: sprintfChildFrame :: st) = some u ∧
      Path (sprintfAt 0 Fn.sprintf.b0 c.args c.mem st) u

/-- The in-memory writer returns to its calling frame with the original sn_write
    post. The physical file pages remain protected at every copy instruction. -/
def StringWrite : Prop :=
  ∀ {c S co b d q space}, SnInput c S co b d q space →
    ∃ o, SnResult c S co b d q space o ∧
      ∀ st u, ChatStack st → Thread.ret image st o = .next u →
        Path ((snAt 0 Fn.sn_write.b0 c.args c.mem).withStack st) u

def FormatEmit : Prop :=
  ∀ {c : PrintCall} {core}, c.format = .pair → SprintfEntry c → SnCore c core → core.args[22].get 1 = 0 →
    ∃ o, core.Returns o ∧ word o.values 0 = BitVec.ofNat 64 (payload c).length ∧ o.values[22] = core.args[22] ∧
      SnFinal (stringBase c) (output c).1 (payload c).length core o.store ∧
      snBytes (output c).1 (stringFile (stringBase c)) o.store = payload c ∧
      ∀ st u, ChatStack st → Thread.ret image st o = .next u →
        Path ((Musl.Fmt.Print.block 0 Fn.printf_core.b0 core.args core.mem).withStack st) u

end ProvableZdr.Llama2c.Parts.Chat.NativeEncode
