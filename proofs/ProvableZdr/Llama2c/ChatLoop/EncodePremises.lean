import ProvableZdr.Llama2c.ChatLoop.Public.PipePaths
import ProvableZdr.Llama2c.ChatLoop.Prompt.Encode

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Public

/-- The reached encode call receives the selected heap and the pages reserved for
    the remaining positions. Its continuation receives the successor reserve. -/
structure ChatEncodePremises (a : Public.Activation) : Type where
  encodeCost : Nat
  atEncode : ∀ {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64) (s : Prompt.Site) (pos : Nat)
    {acc v m cArgs cMem H pipePhase b} {bytes : Musl.Stdio.Formats.Bytes},
    let again := Prompt.Encode.repeated s
    let call : Call := ⟨cArgs, cMem⟩
    Prompt.Encode.Handoff s v m cArgs cMem bytes →
    PipeStdioInv a.launch (FileHeap.owns H) a.files { a.launch.initial with external := cMem } →
    ChatInputAt a.launch { a.launch.initial with external := cMem } pipePhase →
    CallsTaskEntry cMem a.tid →
    Public.Logged obs base acc →
    a.persistent cMem →
    a.heapFacts cMem H →
    encodeReserveAt (a.loop tokens).sortedSlot pos cMem H →
    pos < 512 →
    (if again then ((word v 5).setWidth 32).toNat else 0) = pos →
    word v 4 = Alloc.sp a.caller →
    word v 13 = word a.caller.args 2 →
    savedControls v = savedControls a.caller.args →
    (v[22]'(by decide)).get 1 = 0 →
    memLoad m (word v 4 + 8) 64 = tokens →
    memLoad m (word v 4 + 32) 64 = word a.caller.args 6 →
    KeptBytes m cMem (Prompt.Encode.renderWrites s (word v 4) (bytes.length + 1) ++ [(word v 4 - 8, 8)]) →
    Output.Epilogue.Saved a.caller cMem →
    memLoad cMem (Alloc.sp a.caller + 8) 64 = tokens →
    memLoad cMem (Alloc.sp a.caller + 16) 64 = Alloc.sp a.caller + 656 →
    memLoad cMem (Alloc.sp a.caller + 24) 64 = word a.caller.args 7 →
    memLoad cMem (Alloc.sp a.caller + 32) 64 = word a.caller.args 6 →
    memLoad cMem (Alloc.sp a.caller + 44) 32 = 512 →
    (∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152) →
    (∃ user, user.length < 512 ∧ CString cMem (Alloc.sp a.caller + 656) user) →
    (∀ o rs, call.Returns o → Public.history.holds rs →
      Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch cMem →
      Loop.CountEntry (a.loop tokens) again pos o.values o.store →
      Musl.Fmt.Region o.store (word o.values 4 - 232) 232 →
      Musl.Stdio.StackApart o.store a.files [(word o.values 4 - 8, 8)] →
      CallsTaskEntry o.store a.tid →
      (∃ H' pipePhase' epoch' user',
        Loop.ReservedPipeMemoryAt a.launch (a.loop tokens) o.store H' pipePhase' epoch' user' (pos + 1) ∧
        a.persistent o.store) →
      CallsSegment L a.tid obs (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
        b (acc ++ callsObserved obs rs) (Assistant.guide again o.values o.store st)) →
    let t := Prompt.Encode.called again cArgs cMem
    CallsSegment L a.tid obs (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      (encodeCost + b) acc (t.withStack (t.stack ++ st))

end ProvableZdr.Llama2c.ChatLoop
