import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Preserve the invariant on the resume case. -/
theorem walkResume :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ {p x y id a}, Parts.Chat.ChatWalkInv l ds H p x →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.resume id a) = .next y [] →
    PipeEffects l x.machine (.resume id a) y.machine →
    Parts.Chat.ChatWalkInv l ds H (p ++ [.resume id a]) y := by
  intro l device ds H cut here exhausted calls p x y id a inv away go eff
  obtain ⟨n, acc, _, _, rank⟩ := inv.progress.resolve_left away
  have rejected : Engine.step Spec.P x.machine (.resume id a) = .reject := by
    apply engine_resume_notBlocked
    intro task found _ _ blocked
    obtain rfl := inv.phys.only id task found
    cases rank with
    | running _ run _ _ =>
      obtain ⟨t, selected, phase⟩ := run.user
      cases Option.some.inj (selected.symm.trans found)
      rw [phase] at blocked
      cases blocked
    | pending _ call _ _ =>
      obtain ⟨t, e, selected, phase, _⟩ := call.pending.entry
      cases Option.some.inj (selected.symm.trans found)
      rw [phase] at blocked
      cases blocked
  rw [vm_reject rejected] at go
  cases go

end ProvableZdr.Llama2c.Parts.Chat
