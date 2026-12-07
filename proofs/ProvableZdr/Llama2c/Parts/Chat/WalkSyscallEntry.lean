import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatNativeRules

import ProvableZdr.Llama2c.MapWeights.ImmediateStore

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Chat Certificates.ChatCode.RegisteredExt Mallocng.ScratchDepth.Interior

/-- Enter a pending syscall and record its request. -/
theorem walkSyscallEntry :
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
    Parts.Chat.ChatRequests l y →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    PipeEffects l x.machine (.run i) y.machine →
    ¬ (∃ out, Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) →
    Parts.Chat.ChatPending l y →
    Parts.Chat.ChatWalkInv l ds H (p ++ [.run i]) y := by
  intro l device ds H cut here exhausted calls p x y i inv ledger requests before go eff back pending
  obtain ⟨n, acc, bound, history, rank⟩ := inv.progress.resolve_left before
  cases rank with
  | pending _ call _ _ =>
    obtain ⟨_, _, found, phase, _⟩ := call.pending.entry
    rw [vm_reject (engine_run_pending i call.pending.current found phase)] at go
    contradiction
  | @running _ _ _ u ag run alone suffix =>
    cases suffix with
    | stop term =>
      rcases term with (⟨f, out, rs, hf, last, st, fin, post, _⟩ | ⟨_, _, exit, _⟩) |
        ⟨_, rs, fault, _⟩
      · have tag : out.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ :=
          post.returned.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64, pc⟩ : Value))
            (chatEntryReturnWord cut here))
        have ret : ReturnThread Img.image mainCaller out u := ⟨f, hf, last, st, fin⟩
        obtain ⟨_, step, runY, _⟩ := Img.instrs.run_step
          (ret.step.trans (Llama2c.Main.LegPlans.Site.chat.ret (outer := []) tag)) ag run i
        cases step.symm.trans go
        exact (back ⟨_, runY⟩).elim
      · exact exit.elim
      · obtain ⟨cert⟩ := fault.2.1
        have single := (ag.running run).1 ▸ cert.alone
        obtain ⟨task, found, user⟩ := run.user
        obtain rfl := Option.some.inj (found.symm.trans single.found)
        by_cases clear : cert.task.clearChildTid = 0
        · obtain ⟨_, fired, _⟩ := ProvableZdr.Llama2c.MapWeights.FaultExit.immediateStore ag run cert inv.phys.safe
            user (inv.phys.kernel.quiet _ _ single.found).signals clear i
          cases go.symm.trans fired
        · obtain ⟨_, fired, _⟩ := cert.staged ag run clear i
          cases go.symm.trans fired
    | step inst tail =>
      obtain ⟨_, fired, runY, _⟩ := Img.instrs.run_step inst ag run i
      cases fired.symm.trans go
      obtain ⟨_, _, _, _, _, pend⟩ := pending
      cases runY.position.symm.trans pend.position
    | @call m _ _ args store f fn site cont frames pred keep inst sys ready answers tail =>
      obtain ⟨_, fired, agY, change, regs, pend, num, vals⟩ := ag.run_call Img.instrs run inst sys i
      cases fired.symm.trans go
      have stored := (running_relation ag run).store
      have atCall : CallAt Img.instrs.lifting l.tid args fn f site cont frames pred y regs x.machine.external :=
        ⟨agY, pend, num, vals, change.onlyTask alone, stored ▸ ready, change⟩
      obtain ⟨task, e, found, phase, _⟩ := pend.entry
      have phys := inv.phys.of_phaseChanged run.current change ⟨task, found, .inr ⟨e, phase⟩⟩
      have member : chatAllocMember f := by
        have mem := inv.runningMember before run
        rcases Thread.step_kernel inst with ⟨_, eqn⟩ | ⟨_, eqn, _⟩ <;> cases eqn <;> exact mem
      have path := rowPrefixNext inv.exhausted (inv.machine.symm ▸ (step_next go).1)
      refine ⟨.step inv.reach before go eff, phys, agY, ?_, ?_, ?_, requests.pipe, ?_, ?_,
        .inr ⟨m+2, acc, by omega, ?_, .pending keep atCall answers tail⟩, ledger⟩
      · simpa only [List.append_assoc] using path.1
      · simpa only [List.append_assoc] using path.2
      · intro stop
        obtain ⟨t, hit, user⟩ := stop.1.1.1.user
        cases Option.some.inj (hit.symm.trans found)
        rw [phase] at user
        contradiction
      · intro g s c stk r other
        cases pend.position.symm.trans other.position
        exact member
      · intro _ t other
        cases other.position.symm.trans pend.position
      · simpa only [List.append_assoc, replyAfter] using history.step (.run i)

end ProvableZdr.Llama2c.Parts.Chat
