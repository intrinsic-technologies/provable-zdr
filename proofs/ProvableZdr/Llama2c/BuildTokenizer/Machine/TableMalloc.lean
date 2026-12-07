import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableScope
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AllocatorWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Instruction
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Allocators

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth.Interior Img

/-- Run the public malloc on its actual caller stack. Both tokenizer table
    sizes use the same ordinary count. An expiry charges its one armed timer. -/
theorem tableMallocAt {l entry start stack c w t stop b} (rule : KernelState × Decision → Prop)
    (pre : (mallocSpec rule).pre c w start.machine.external)
    (enter : Thread.enterFn image "malloc" w start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (eqn : atPrefix l entry = start.machine)
    (memory : Calls.AllocatorReplies.PhysicalFacts l start.machine)
    (sites : ∀ {q x}, AllocatorInterior l instrs entry start stack q x → SiteFacts l q)
    (resume : ∀ {q x acc u o}, AllocatorInterior l instrs entry start stack q x → NativeReplies l entry q acc →
      Agrees instrs.lifting x → Running x l.tid u → ReturnThread image stack o u → (mallocSpec rule).post c o acc →
      ∃ v, Thread.ret image stack o = .next v ∧ ∀ i y,
        (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
        Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
        Calls.AllocatorReplies.PhysicalFacts l y.machine → IndexedToCut l .tokenizerBack stop (q++[.run i]) y.machine b) :
    IndexedToCut l .tokenizerBack stop entry start.machine
      (b+(callsBudget image "malloc" (mallocSpec rule) 0+1+armedCount start.machine.external)) := by
  have verified := public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)
  have walk := admitted_walk verified (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet,h.1.sys.ready.kvm⟩)
    (fun hc => ⟨hc.call.mem.current,rule,fun _ _ post => post.1⟩) (fun _ _ _ _ bad => bad.elim)
    l entry start stack c w t pre enter ag run only floor sockets zombies
  have observed := malloc_observedInteriorFacts rule l entry start stack c w t pre enter ag run only floor sockets zombies
  have pcs : MallocReach.certificate.InteriorPC l entry start stack :=
    MallocReach.interiorPC rule l entry start stack c w t pre enter ag run only floor sockets zombies
  let scope : TableScope l (mallocSpec rule) c entry start stack stop b :=
    { walked := walk
      forms := observed.observed
      ranked := malloc_rankedReturn rule l entry start stack c w t pre enter ag run only floor sockets zombies
      returns := fun _ _ bad => bad.elim
      safe := fun inside => (Calls.AllocatorReplies.interiorFacts WriteForms.mallocWrites walk (fun p => (pcs p).1) memory inside).safe
      sites := sites
      resume := by
        intro q x acc u o inside hist agrees running ret post
        obtain ⟨v,pop,next⟩ := resume inside hist agrees running ret post
        refine ⟨v,pop,?_⟩
        intro i y go agrees' running' alone
        have src := Calls.AllocatorReplies.interiorFacts WriteForms.mallocWrites walk (fun h => (pcs h).1) memory inside
        have forms := WriteForms.mallocWrites.cursor (running_relation agrees running).boundary ((pcs inside).1.running running).fn
        exact next i y go agrees' running' alone (src.instruction forms agrees running agrees' running' (ret.step.trans pop)) }
  obtain ⟨u,entered,segment⟩ := verified.budget 0 c w _ (Nat.zero_le _) pre stack
  cases Option.some.inj (entered.symm.trans enter)
  obtain ⟨_,progress,_,initial⟩ := segment instrs.knows instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scope.toCut (.entryState ex eqn) .start (.running ag run only (progress.callSteps _ [] _ initial))

end ProvableZdr.Llama2c.BuildTokenizer.Machine
