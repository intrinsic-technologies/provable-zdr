import ProvableZdr.Llama2c.MapWeights.InteriorSites
import ProvableZdr.Llama2c.MapWeights.Outside
import ProvableZdr.Llama2c.MapWeights.MallocReturn
import ProvableZdr.Llama2c.Main.Cleanup.AllocatorScope
import ProvableZdr.Llama2c.Main.Cleanup.FreePhysics
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Allocators

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth Interior Img

/-- Follow an actual mapper allocation to its first RET. The continuation
    starts at the reached caller block with its heap, receipt and page history. -/
theorem Allocation.scopedMalloc {a : Allocation} {l ds entry start s ns remaining c args t row b}
    (F : CallerFrame l instrs (RowStop l .weights row)) (held : F.holds start)
    (pre : (mallocSpec replyRule).pre c args start.machine.external)
    (enter : Thread.enterFn image "malloc" args start.machine.external (a.frames s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = start.machine)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64) (size : (reg start.machine .rdi).toNat = a.bytes)
    (heap : HeapAt l entry c.H) (env : c.E = heapEnv l)
    (prior : MapperPops l ds entry ns) (closed : heapCallsClosed l entry)
    (initial : PageAllowance l ds (Budget.need 1264)) (order : ns ++ a.bytes :: remaining = Concrete.weights)
    (imageBound : (firstHeap l).dataBase ≤ 3) (limit : CurrentDataLimit (atPrefix l entry).external)
    (admitted : AtPC l (atPrefix l entry) 0x40639d)
    (wordAt : Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 a.retPC.toNat)
    (saved : c.call.ret = a.retPC) (sp : c.call.rsp = reg (atPrefix l entry) .rsp)
    (mem : c.call.mem = (atPrefix l entry).external) (charge : (word c.call.args 7).toNat = a.bytes)
    (time : F.expiryBudget ≤ b)
    (next : ∀ {now x acc u o i y J}, AllocatorInterior l instrs entry start (a.frames s) now x →
      NativeReplies l entry now acc → Running x l.tid u → ReturnThread image (a.frames s) o u →
      HeapTrace c.call.mem.current replyRule acc → HeapPost c o J 720 (some a.bytes) →
      BytesKept c.call.mem o.store c.H.allocs →
      ((word o.values 0 = 0 ∧ J.allocs = c.H.allocs) ∨ NewAlloc c.E o.store c.H J (word o.values 0) a.bytes) →
      (linuxUserVM image instrs.knows).step x (.run i) = .next y [] → F.holds y → Agrees instrs.lifting y →
      Running y l.tid (block (a.callLabel+1) a.resumeBody o.values o.store s) → OnlyTask y.machine l.tid →
      let finish := now ++ [.run i]
      HeapAt l finish J → MapperPops l ds finish (ns ++ [a.bytes]) → heapCallsClosed l finish →
      IndexedToCut l .weightsBack (RowStop l .weights row) finish y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) entry start.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1)) := by
  have cert : mapperMallocPC.InteriorPC l entry start (a.frames s) := malloc_interiorPC mapperMallocPC (by decide) replyRule l entry start _ c args t pre enter ag run only floor sockets zombies
  have forms := malloc_observedInteriorFacts replyRule l entry start _ c args t pre enter ag run only floor sockets zombies
  have native := malloc_tightNativeReturn replyRule l entry start _ c args t pre enter ag run only floor sockets zombies
  have contract := public_malloc_of_impl (Malloc.Public.malloc_satisfies replyRule)
  have walked := admitted_walk contract (by decide)
    (fun _ _ _ pre => ⟨pre.1.sys.ready.quiet,pre.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,replyRule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start _ c args t pre enter ag run only floor sockets zombies
  have scope : AllocatorScope l (mallocSpec replyRule) c entry start (a.frames s)
      .weightsBack (RowStop l .weights row) b (fun _ x => F.holds x) F := by
    refine ⟨fun h => h,fun _ h early go _ => F.kept h early go,fun inside go => freeObserved walked forms.observed inside go,
      fun inside _ => mapperMallocInteriorSites pre enter ag run only floor sockets zombies inside room size prior closed heap initial order imageBound limit,
      fun inside _ stop => (outsideWeightsBack cert inside stop.1).elim,
      malloc_rankedReturn replyRule l entry start _ c args t pre enter ag run only floor sockets zombies,
      fun _ _ h => h.elim,?_⟩
    intro now x acc u o path heldNow log _ running ret _
    obtain ⟨trace,J,post,kept,outcome⟩ := native.post path log running ret
    change HeapPost c o J 720 (some (word c.call.args 7).toNat) at post
    rw [charge] at post outcome
    refine ⟨_,a.returnBlock post saved,?_⟩
    intro i y early go agree back alone
    obtain ⟨live,at_⟩ := path.physical
    have move := (step_next go).1
    rw [←at_] at move
    obtain ⟨ex,eqn⟩ := rowPrefixNext live move
    change atPrefix l (now ++ [.run i]) = y.machine at eqn
    have physical := running_relation agree back
    obtain ⟨history,shut,receipt,rax⟩ := a.payReturn pre enter ag run only floor sockets zombies path room state size prior closed
      admitted wordAt post saved sp mem (eqn ▸ physical) ex (eqn ▸ back.current) (eqn ▸ back.user)
    apply next path log running ret trace post kept outcome go (F.kept heldNow early go) agree back alone _ history shut
    apply heapAtAnnotatedPop heap receipt _ rax (env ▸ post.inv) post.dataBase post.charge
    rw [eqn]
    exact (running_relation agree back).store
  obtain ⟨u,entered,game⟩ := contract.budget 0 _ _ _ (Nat.le_refl _) pre (a.frames s)
  obtain rfl := Option.some.inj (entered.symm.trans enter)
  obtain ⟨_,progress,_,init⟩ := game _ instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scope.toCut (.entryState ex state) held .start (.running ag run only (progress.callSteps _ [] _ init)) time

end ProvableZdr.Llama2c.MapWeights
