import ProvableZdr.Llama2c.Parts.Chat.WalkReply

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Chat Certificates.ChatCode.RegisteredExt

/-- Preserve the invariant on the trigger case. -/
theorem walkTrigger :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ {p x y f a}, Parts.Chat.ChatWalkInv l ds H p x →
    Parts.Chat.ChatWalkLedger l ds H (p ++ [.trigger f a]) y →
    Parts.Chat.ChatRequests l y →
    Parts.Chat.RankExpiry l ds H →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.trigger f a) = .next y [] →
    PipeEffects l x.machine (.trigger f a) y.machine →
    Parts.Chat.ChatWalkInv l ds H (p ++ [.trigger f a]) y := by
  intro l device ds H cut here exhausted calls p x y f a inv ledger requests expiry before go eff
  obtain ⟨k, acc, bound, history, rank⟩ := inv.progress.resolve_left before
  have rankY := expiry inv before history rank go
  have logY : NativeReplies l ds (ds ++ (p ++ [.trigger f a])) acc := by
    simpa only [List.append_assoc, replyAfter] using history.step (.trigger f a)
  obtain ⟨ex, atY⟩ := WalkReply.stepPrefix inv go
  have ag := inv.agrees.of_step Img.instrs.runRule go
  have location : (∃ u, Running y l.tid u ∧ chatAllocMember u.fn) ∨
      ∃ g site cont stk regs, PendingCall y l.tid g site cont stk regs ∧ chatAllocMember g := by
    rcases inv.agrees.trigger_every f a with rejected | ⟨_, st, dl, tm, found, target, armed, fired, _⟩
    · rw [rejected] at go
      contradiction
    rw [fired] at go
    cases go
    cases rank with
    | running _ run _ _ =>
      have member := inv.runningMember before run
      exact .inl ⟨_, run.expired f st dl tm, member⟩
    | pending keeps call _ _ =>
      exact .inr ⟨_, _, _, _, _, (call.expired Img.instrs keeps tm found target armed).pending,
        inv.pendingMember call.pending⟩
  refine ⟨.step inv.reach before go eff, inv.phys.of_expiry inv.agrees go, ag,
    ex, atY, ?_, requests.pipe, ?_, ?_, .inr ⟨k, acc, bound, logY, rankY⟩, ledger⟩
  · intro stop
    rcases location with ⟨_, run, member⟩ | ⟨_, _, _, _, _, pending, _⟩
    · exact (WalkReply.runningOutside ag run member stop).elim
    · obtain ⟨t, hit, user⟩ := stop.1.1.1.user
      obtain ⟨t', e, hit', phase, _⟩ := pending.entry
      cases hit.symm.trans hit'
      rw [user] at phase
      contradiction
  · intro g site cont stk regs other
    rcases location with ⟨_, run, _⟩ | ⟨_, _, _, _, _, pending, member⟩
    · cases run.position.symm.trans other.position
    · cases pending.position.symm.trans other.position
      exact member
  · intro _ u other
    rcases location with ⟨_, run, member⟩ | ⟨_, _, _, _, _, pending, _⟩
    · exact (other.thread_eq run).symm ▸ member
    · cases pending.position.symm.trans other.position

end ProvableZdr.Llama2c.Parts.Chat
