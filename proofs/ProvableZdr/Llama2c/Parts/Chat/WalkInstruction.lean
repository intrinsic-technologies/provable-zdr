import ProvableZdr.Llama2c.Parts.Chat.WalkInstruction.RunStep
import ProvableZdr.Llama2c.Parts.Chat.WalkInstruction.Closure
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform
open Mallocng.ScratchDepth.Interior

/-- Preserve the invariant on the instruction case. -/
theorem walkInstruction :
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
    ¬ Parts.Chat.ChatAllocatorRet l x (.run i) →
    ¬ (∃ u, Running x l.tid u ∧ u.fn ∈ Mallocng.ScratchDepth.Interior.allocatorNames) → Parts.Chat.ChatWalkInv l ds H (p ++ [.run i]) y := by
  intro l _ ds H cut here _ _ p x y i inv ledger writes replayX notStop go eff notBack notPending _ _ _
  apply WalkInstruction.stepRunInvOfMember cut here inv ledger writes notStop go eff notBack notPending
  intro u v run hinst hrun'
  by_cases ret : ∃ out, ReturnThread Img.image u.stack out u
  · obtain ⟨out, hret⟩ := ret
    have hretStep : Thread.ret Img.image u.stack out = .next v := hret.step.symm.trans hinst
    obtain ⟨_, _, ⟨frames, hstk, hframes⟩, _⟩ := replayX notStop run
    cases frames with
    | nil =>
      simp only [List.nil_append] at hstk
      rw [hstk] at hretStep
      unfold mainCaller at hretStep
      rw [Thread.ret_call] at hretStep
      split at hretStep
      · rename_i hacc
        have htag : out.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ := by
          cases htag' : out.tag with
          | none => simp [Frame.accepts, htag'] at hacc
          | some val =>
            simp [Frame.accepts, htag'] at hacc
            exact congrArg some hacc.symm
        have hpop : Thread.ret Img.image mainCaller out = .next (Llama2c.Main.LegPlans.Site.chat.back out []) :=
          Llama2c.Main.LegPlans.Site.chat.ret (outer := []) htag
        have hretStep' : Thread.ret Img.image mainCaller out = .next v := by
          unfold mainCaller
          rw [Thread.ret_call, ite_eq_left hacc]
          exact hretStep
        have hvEq : v = Llama2c.Main.LegPlans.Site.chat.back out [] := by
          have := hretStep'.symm.trans hpop
          cases this
          rfl
        exact (notBack ⟨out, hvEq ▸ hrun'⟩).elim
      · cases hretStep
    | cons fr rest =>
      obtain ⟨f, k, pc, rfl, hfMem, _⟩ := hframes fr List.mem_cons_self
      rw [hstk, List.cons_append, Thread.ret_call] at hretStep
      split at hretStep
      · have henter := Thread.Outcome.ofOption_eq_next.mp hretStep
        obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some henter
        exact hfMem
      · cases hretStep
  · exact WalkInstruction.closureNext (running_relation inv.agrees run).boundary
      (running_relation (inv.agrees.of_step Img.instrs.runRule go) hrun').boundary
      (inv.runningMember notStop run) (fun out h => ret ⟨out,h⟩) hinst

end ProvableZdr.Llama2c.Parts.Chat
