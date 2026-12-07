import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- WalkReceipts for the complete chat trace. -/
theorem returnReceipts {l ds H p y} (inv : Parts.Chat.ChatWalkInv l ds H p y)
    {out} (back : Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) :
    WalkReceipts l (ds ++ p) ds (ds ++ p) :=
  (inv.ledger.returned out back).2.receipts

end ProvableZdr.Llama2c.Parts.Chat
