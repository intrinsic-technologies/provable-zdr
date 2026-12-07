import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.Parts.Chat.WalkPublicEntry.RunStep

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Seal the native receipt on an allocator return. -/
theorem walkAllocatorRet :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ {p x y i}, Parts.Chat.ChatWalkInv l ds H p x →
    Parts.Chat.ChatWalkLedger l ds H (p ++ [.run i]) y →
    Parts.Chat.ChatWrites l x →
    Parts.Chat.ChatReplay l ds x →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    PipeEffects l x.machine (.run i) y.machine →
    ¬ (∃ out, Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) →
    ¬ Parts.Chat.ChatPending l y →
    ¬ Llama2c.Main.BuildTokenizerSampler.publicAt l (ds ++ p) →
    Parts.Chat.ChatAllocatorRet l x (.run i) →
    Parts.Chat.ChatWalkInv l ds H (p ++ [.run i]) y := by
  intro l _device ds H cut here _exhausted _calls p x y i inv ledgerY writesX replayX notStop go eff notBack notPending _notPub allocRet
  exact WalkPublicEntry.stepRunInvOfMember cut here inv ledgerY writesX notStop go eff notBack notPending
    fun {u v} run hinst hrun' =>
      WalkPublicEntry.allocatorRetMemberNextOfReplay replayX notStop notBack allocRet run hinst hrun'

end ProvableZdr.Llama2c.Parts.Chat
