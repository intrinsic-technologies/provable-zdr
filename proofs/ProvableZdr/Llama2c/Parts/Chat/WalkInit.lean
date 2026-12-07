import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Initialize the ranked chat walk and the empty receipt log. -/
theorem walkInit :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ {t}, Thread.enterFn Img.image "chat" (argsOf (Machine.ThreadContext.capture (atPrefix l ds)))
      (atPrefix l ds).external mainCaller = some t →
    Parts.Chat.ChatWalkInv l ds H [] (launchThread Img.image (atPrefix l ds) l.tid (some t)) := by
  intro l _ ds H cut here exhausted calls t entered
  obtain ⟨t₀, same, ag, run, only⟩ := enterChat here
  cases Option.some.inj (same.symm.trans entered)
  have fn : t.fn = "chat" := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some entered
    rfl
  have noSys {e : SyscallEntry} :
      ¬ ∃ tk, (atPrefix l ds).external.task? l.tid = some tk ∧ tk.phase = .syscall e := by
    rintro ⟨tk, found, phase⟩
    obtain ⟨_, hit, user⟩ := here.1.1.user
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at phase
    cases phase
  refine ⟨.start entered, ChatPhysInv.ofCut cut here, ag, by simpa using exhausted,
    by rw [List.append_nil]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro stop
    exact False.elim ((by decide : Cut.chat.pc ≠ Cut.chatBack.pc)
      (here.1.1.rip.symm.trans stop.1.1.1.rip))
  · intro e pending
    exact (noSys pending.2.1).elim
  · intro f site cont stk regs pend
    obtain ⟨_, _, found, phase, _⟩ := pend.entry
    exact (noSys ⟨_, found, phase⟩).elim
  · intro _ u active
    rw [active.thread_eq run, fn]
    exact .inl (by decide)
  · let S := Public.spec ((chatCosts l).toPublic l)
    let c := chatActivationAt l ds H
    have e := chatEntryAtCut cut here (ChatPersistent l (atPrefix l ds)) chatExit (ChatFault l)
    have pre : S.pre c _ _ := ⟨⟨rfl,rfl⟩,
      ⟨⟨e.current,e.room,e.code,e.steps,e.system,e.user,e.heap,e.high,e.apart,e.pushApart,
        e.emptyOutput,e.keepStreams⟩,calls⟩⟩
    have contract : SatisfiesCalls Img.image "chat" S :=
      Public.contract (Malloc.Public.heapContracts replyRule) Activation.scannerRuns
    obtain ⟨v, ent, body⟩ := Calls.budget contract 0 c _ _ (Nat.le_refl _) pre mainCaller
    cases Option.some.inj (ent.symm.trans entered)
    obtain ⟨_, progress, _, init⟩ := body _ Img.instrs.lifting l.tid here.1.1.current only
      (KernelState × Decision) ReplyHistory []
    exact .inr ⟨_, [], Nat.le_refl _, by simpa using (NativeReplies.start (l := l) (entry := ds)),
      .running ag run only (progress.callSteps _ [] _ init)⟩
  · refine ⟨⟨[], by simpa using (InvocationLedger.start (l := l) (row := ds) (x := _)), by simp⟩,
      ⟨[], [], H, [256000], 0, rfl, by simpa using ChatLedgerAt.atCut cut, ?_⟩,
      by simpa using Parts.Chat.chatPagesAtCut cut,
      by simpa using siteFactsAtChatEntry ⟨here,H,cut⟩, ?_⟩
    · intro entry stop rest eq lt
      have := congrArg List.length eq
      simp only [List.length_append, List.length_nil, Nat.add_zero] at this lt
      omega
    · intro out back
      have wrong := congrArg Thread.fn (run.thread_eq back)
      change t.fn = "main" at wrong
      rw [fn] at wrong
      exact absurd wrong (by decide)

end ProvableZdr.Llama2c.Parts.Chat
