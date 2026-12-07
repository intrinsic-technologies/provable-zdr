import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Preserve the invariant on the reap case. -/
theorem walkReap :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ {p x y id}, Parts.Chat.ChatWalkInv l ds H p x →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.reapExternal id) = .next y [] →
    PipeEffects l x.machine (.reapExternal id) y.machine →
    Parts.Chat.ChatWalkInv l ds H (p ++ [.reapExternal id]) y := by
  intro l device ds H cut here exhausted calls p x y id inv away go eff
  obtain ⟨_, _, staged, _⟩ := inv.phys.kernel.staged
  rw [vm_reject (engine_reap_noExternalZombie id staged.zombies)] at go
  cases go

end ProvableZdr.Llama2c.Parts.Chat
