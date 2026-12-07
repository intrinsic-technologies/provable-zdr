import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- The ledger-selected heap at the return successor: its main frame, HeapAt and budget at chatBack. -/
theorem returnHeap {l ds H p y} (inv : Parts.Chat.ChatWalkInv l ds H p y)
    {out} (back : Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) :
    let a := chatActivationAt l ds H
    ∃ J t sorted, Public.MainFrame a.env a.session.ckpt a.tp J out t sorted ∧
      HeapAt l (ds ++ p) J ∧ BudgetAt l .chatBack J :=
  (inv.ledger.returned out back).1

end ProvableZdr.Llama2c.Parts.Chat
