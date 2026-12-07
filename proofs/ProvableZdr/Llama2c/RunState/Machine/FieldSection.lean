import ProvableZdr.Llama2c.RunState.Machine.RoundRun
import ProvableZdr.Llama2c.RunState.Machine.RoundMemory
import ProvableZdr.Llama2c.Main.Cleanup.FreeContinuation

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior Llama2c.Main.Cleanup

/-- Prepend the complete physical calloc to the rest of a field walk.
    Each exit from the invocation is its first matching RET. The caller
    receives the native post on the very prefix that closed the outer ledger. -/
theorem fieldSection {l f row H outer c args target ns k reserve ds start}
    (a : Round l f row H (invocation ds start f outer) outer c args target)
    (first : RoundPhase l f row (invocation ds start f outer) c args target ds start)
    (runtime : FieldRuntime CallocReach.certificate l ds start (f.frames outer) c)
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width)
    (saved : c.call.ret=f.pc) (prior : Receipts l ds c.H ns k)
    (initial : Calls.AllocatorReplies.PhysicalFacts l start.machine)
    (armed : armedCount start.machine.external≤armedCount l.initial.external)
    (device : PipeDevice l)
    (next : ∀ {now y o J rs}, (Ladder.trace P l.initial now).ending=.exhausted → atPrefix l now=y.machine →
      Running y l.tid (block (f.label+1) f.afterBody o.values o.store outer) → Agrees instrs.lifting y → OnlyTask y.machine l.tid →
      InvocationLedger l row now y [] [] → HeapAt l now J → Receipts l now J (f.bytes::ns) k →
      EveryReceipt l now (allowanceBefore f+Budget.need f.bytes) → Calls.AllocatorReplies.PhysicalFacts l y.machine →
      HeapTrace c.call.mem.current replyRule rs → HeapPost c o J callocScratch (some f.bytes) →
      BytesKept c.call.mem o.store c.H.allocs →
      J.allocs=(if word o.values 0=0 then c.H.allocs else (word o.values 0,f.bytes)::c.H.allocs) →
      (word o.values 0≠0 → Readable o.store (word o.values 0) f.bytes ∧ Writable c.E.code o.store (word o.values 0) f.bytes) →
      RowSuffix l .state (atPrefix l row) reserve now y) :
    RowSuffix l .state (atPrefix l row)
      (reserve+(callsBudget image "calloc" (callocSpec replyRule) 0+1+armedCount l.initial.external)) ds start := by
  let root := invocation ds start f outer
  have begin_ := a.live.inside.physical
  have pos : atPrefix l ds=start.machine := begin_.2
  have store : c.call.mem=start.machine.external := (runningAt a.agrees a.running).1
  have sp := (outerRegisters a.agrees a.running).2.2.1
  have ptr : c.call.rsp=reg (atPrefix l ds) .rsp := by rw [pos];exact sp
  have source : c.call.mem=(atPrefix l ds).external := by rw [pos];exact store
  let S := callocSpec replyRule
  let finish : FreeSectionEnd l S c ds start (f.frames outer) (RowSuffix l .state (atPrefix l row) reserve) := by
    refine ⟨fun inside => ⟨(runtime.physical initial inside).safe,(runtime.physical initial inside).pipe⟩,?_⟩
    intro now x rs t o inside log good run ret post
    obtain ⟨_,J,charged,_,_,_⟩ := callocResult post count width
    have guard := charged.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) saved)
    have pop : Thread.ret image (f.frames outer) o=.next (block (f.label+1) f.afterBody o.values o.store outer) := by
      rw [Field.frames,Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
      cases f <;> rfl
    refine ⟨_,pop,?_⟩
    intro i y go agree running only
    obtain ⟨aliases,tail⟩ := a.atRet (a.phase first inside) (d:=.run i) ⟨i,t,o,rfl,run,ret⟩
    have atSource := inside.physical
    have reached := rowPrefixNext atSource.1 (atSource.2.symm ▸ (step_next go).1)
    obtain ⟨_,ledger,_,allowance,trace,J,paid,hist,hp,kept,allocs,access⟩ :=
      outerFirstReturn f outer c tail runtime.walk runtime.pc runtime.ranked.native
        (.entryState atSource.1 atSource.2) log rfl rfl rfl saved a.env count width source ptr a.cut.closed a.account prior good run ret go
    exact next reached.1 reached.2 running agree only ledger paid hist allowance
      (memoryAtFieldReturn initial store (runtime.physical initial inside) good run ret pop agree running hp)
      trace hp kept allocs access
  let n := callsBudget image "calloc" S 0
  have contract := (Calloc.calloc_satisfies (Malloc.Public.malloc_satisfies replyRule)).budget 0
  obtain ⟨t,en,prog⟩ := contract c c.call.args c.call.mem (Nat.le_refl _) a.native (f.frames outer)
  cases Option.some.inj (en.symm.trans (Calloc.enter0 ..))
  obtain ⟨_,progress,_,init⟩ := prog instrs.knows instrs.lifting l.tid (store ▸ a.running.current) (store ▸ a.only) _ ReplyHistory []
  apply finish.prepend device runtime.walk runtime.user runtime.ranked (fun _ _ h => h.elim)
    (a.sites first count width) _ begin_.1 begin_.2
    (.running a.agrees a.running a.only (progress.callSteps n [] _ init)) _ (Nat.add_le_add_left armed (n+1))
  intro now x inside
  have live : root.Live l now x := by
    induction inside with
    | entryState => exact a.live
    | step _ before go ih => exact ih.step before go
  apply fieldBeforeBack a.cut _ live
  change reg (atPrefix l ds) .rsp = _
  rw [←ptr,a.entryRsp,(entryArgs a.cut.saved).1]

end ProvableZdr.Llama2c.RunState.Machine
