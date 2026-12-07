import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopReadSeam
import ProvableZdr.Llama2c.Parts.TokenizerLoop
import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Main

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.BuildTokenizer
open Llama2c.BuildTokenizer.Machine

/-- NULL-destination (`dst = 0`) loop `fread` (`LoopReadSeam.nullRead`)
    within `Parts.TokenizerLoop.loopNullBudget`, covering both SIGSEGV fault exit
    and short-read exit. Paired with `LoopReadProof.loopRegularRead` via
    `LoopReadProof.loopReadSeamOf` and the five-stage loop
    `RecordLoop.tokLoopWalk`. -/
theorem loopNullRead :
  ∀ {l entry H₀} (_cut : CutState l .tokenizer entry H₀)
    {f : Build.Field} {dsY : List Decision} {J : HeapState} {y : State image}
    {v w : Regs} {k : KernelData} {fp : Ptr} {pos : Nat},
    (f = .score ∨ f = .piece) →
    0 < (f.size v).toNat → (f.size v).toNat ≤ 27 →
    f.dst v k = 0 →
    (Memory.space y.machine.external).mappingAt? 0 = none →
    f.file v = fp →
    Build.slot v = reg (atPrefix l entry) .rsp - 80 →
    Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368 →
    Llama2c.word v 53 = 0x418078 →
    v[22].get 1 = 0 →
    memLoad y.machine.external (reg (atPrefix l entry) .rsp - 80) 64 = f.pc →
    TokFrame l entry H₀ dsY J y.machine 80 →
    HeapAt l dsY J →
    Calls.AllocatorReplies.PhysicalFacts l y.machine →
    FileStateAt l J y.machine fp pos →
    Build.ReadArgs f v w k →
    y.machine.external = Build.pushed v (f.store v k) f.pc →
    (Ladder.trace P l.initial dsY).ending = .exhausted →
    atPrefix l dsY = y.machine →
    Agrees instrs.lifting y →
    Running y l.tid (freadTarget f w (Build.pushed v (f.store v k) f.pc)) →
    OnlyTask y.machine l.tid →
    TokCont l entry dsY y.machine (Parts.TokenizerLoop.loopNullBudget l) :=
  fun cut => LoopNullRead.nullMain cut

end ProvableZdr.Llama2c.Parts.Tokenizer
