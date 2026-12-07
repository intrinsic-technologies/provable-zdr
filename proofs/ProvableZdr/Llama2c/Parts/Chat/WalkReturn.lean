import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Mallocng.ScratchDepth.Interior

/-- Preserve the invariant on the return case. -/
theorem walkReturn :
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
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    PipeEffects l x.machine (.run i) y.machine →
    (∃ out rs, Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out []) ∧
      Public.Normal (chatActivationAt l ds H) out rs) →
    Parts.Chat.ChatWalkInv l ds H (p ++ [.run i]) y := by
  intro l _ ds H cut here _ _ p x y i inv ledger writes before go eff
  rintro ⟨out, rs, back, normal⟩
  have finish {u v : Thread KernelData} (run : Running x l.tid u)
      (inst : u.step Img.image = .next v) :
      Parts.Chat.ChatWalkInv l ds H (p ++ [.run i]) y := by
    obtain ⟨_, moved, active, agrees⟩ := Img.instrs.run_step inst inv.agrees run i
    cases moved.symm.trans go
    have storeX := (running_relation inv.agrees run).store
    have storeY := (running_relation agrees active).store
    have phys := inv.phys.of_userStep (y := y.machine)
      (by rw [← storeY, ← storeX]; exact thread_step_store inst)
      (by rw [← storeY, ← storeX]; exact Llama2c.Main.BuildTokenizerSampler.threadNextPage inst)
      (writes run inst go)
    have path := rowPrefixNext inv.exhausted (inv.machine.symm ▸ (step_next go).1)
    rw [List.append_assoc] at path
    obtain ⟨stop, boundary⟩ := ledger.atMainReturn cut back normal agrees phys path.1 path.2
    refine ⟨.step inv.reach before go eff, phys, agrees, path.1, path.2,
      fun _ => boundary, ?_, ?_, fun live => (live stop).elim, .inl stop, ledger⟩
    · intro e hp
      obtain ⟨req, _⟩ := (PipeRow.ofUser phys.pipe back.user).pending e hp
      exact ⟨req⟩
    · intro f site cont stk regs pending
      cases back.position.symm.trans pending.position
  obtain ⟨_, _, _, _, rank⟩ := inv.progress.resolve_left before
  cases rank with
  | pending _ call _ _ =>
    obtain ⟨_, _, found, phase, _⟩ := call.pending.entry
    rw [vm_reject (engine_run_pending i call.pending.current found phase)] at go
    contradiction
  | running ag run _ suffix =>
    cases suffix with
    | step inst _ => exact finish run inst
    | call _ _ inst sys _ _ _ =>
      obtain ⟨_, moved, _, _, _, pend, _⟩ := ag.run_call Img.instrs run inst sys i
      cases moved.symm.trans go
      cases back.position.symm.trans pend.position
    | stop endpoint =>
      rcases endpoint with (⟨F, val, hist, hf, last, st, fin, post, _⟩ | ⟨_, _, hExit, _⟩) |
        ⟨_, _, fault, _⟩
      · have tag : val.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ :=
          post.returned.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64, pc⟩ : Value))
            (chatEntryReturnWord cut here))
        have ret : ReturnThread Img.image mainCaller val _ := ⟨F, hf, last, st, fin⟩
        exact finish run (ret.step.trans (Llama2c.Main.LegPlans.Site.chat.ret (outer := []) tag))
      · exact hExit.elim
      · obtain ⟨f⟩ := fault.2.1
        change LinuxUserProofs.VM.step Img.image Img.instrs.knows x (.run i) = .next y [] at go
        by_cases clear : f.task.clearChildTid = 0
        · obtain ⟨_, moved, _⟩ := f.retired ag run clear i
          rw [moved] at go
          cases go
        · obtain ⟨_, moved, _⟩ := f.staged ag run clear i
          rw [moved] at go
          cases go

end ProvableZdr.Llama2c.Parts.Chat
