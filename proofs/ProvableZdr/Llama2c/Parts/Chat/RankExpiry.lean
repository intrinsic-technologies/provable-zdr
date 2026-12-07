import ProvableZdr.Llama2c.Parts.Chat.RankExpiry.Replay

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

/-- Preserve the actual residual rank and native reply log across expiry. -/
theorem rankExpiry {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal) (fault : FaultExpiry l)
    (point : ∀ {p x}, ChatWalkReach l ds p x → ChatReachedPoint l ds H p x) : RankExpiry l ds H := by
  intro p x y k acc file answers inv before _ rank go
  rcases inv.agrees.trigger_every file answers with rejected | ⟨opened,st,dl,tm,found,target,armed,fired,_⟩
  · rw [rejected] at go
    contradiction
  cases fired.symm.trans go
  cases rank with
  | @running _ _ _ u ag run alone suffix =>
    have store := (ScratchDepth.Interior.running_relation ag run).store
    have runY : Running (expiredState x file st dl tm) l.tid
        (u.withStore (expiredKernel u.cursor.store file st dl tm)) := by
      rw [store]
      exact run.expired ..
    have cs := RankExpiry.replayRank cut here fault point suffix tm target armed ag run
      (ag.expired file st dl tm) runY
      (inv.reach.step before fired trivial) (inv.runningMember before run)
      (by rw [store]; exact inv.phys.kernel.low) (by rw [store]; exact found)
      (RankExpiry.historyOfRank (l := l) (ds := ds) (H := H) suffix ag run alone)
    exact .running (ag.expired ..) runY
      (onlyTask_expiredKernel alone file st dl tm) cs
  | pending keeps call every resume =>
    exact .pending keeps (call.expired Img.instrs keeps tm found target armed) every resume

end ProvableZdr.Llama2c.Parts.Chat
