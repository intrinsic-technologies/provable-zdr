import ProvableZdr.Llama2c.RunState.Machine.Annotated
import ProvableZdr.Llama2c.RunState.Machine.TailLedger

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- A suffix starting at the malloc return can include schedules and timer
    expiries. The same enclosing invocations survive up to calloc's first RET. -/
theorem TailLedger.along {l f row root aliases begin_ start now x}
    (initial : TailLedger l f row root aliases begin_ start)
    (walk : Walked l root.key.entry root.start root.stack)
    (locations : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (suffix : AllocatorInterior l instrs begin_ start root.stack now x) :
    TailLedger l f row root aliases now x := by
  induction suffix with
  | entryState => exact initial
  | step _ before go ih => exact ih.next walk locations before go

/-- The first enclosing RET installs the returned pointer at the next
    malloc_run_state block. The native post, page charge and empty ledger
    describe the same exact successor, also when the result is NULL. -/
theorem outerFirstReturn {l row root aliases begin_ start now x i y u o ns k rs}
    (f : Field) (outer : Frames) (c : HeapCall)
    (initial : TailLedger l f row root aliases begin_ start)
    (walk : Walked l root.key.entry root.start root.stack)
    (locations : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (native : NativeReturn l root.key.entry root.start root.stack (callocSpec replyRule) c)
    (suffix : AllocatorInterior l instrs begin_ start root.stack now x)
    (log : NativeReplies l root.key.entry now rs)
    (frames : root.stack=f.frames outer) (request : root.key.request=some f.bytes)
    (caller : root.key.caller=f.pc) (saved : c.call.ret=f.pc) (env : c.E=heapEnv l)
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width)
    (input : c.call.mem=(atPrefix l root.key.entry).external)
    (sp : c.call.rsp=reg (atPrefix l root.key.entry) .rsp)
    (closed : OrdinaryTravel.OutsideHeap l row) (heap : HeapAt l root.key.entry c.H)
    (prior : Receipts l root.key.entry c.H ns k)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u)
    (ret : ReturnThread image root.stack o u)
    (go : (linuxUserVM image instrs.knows).step x (.run i)=.next y []) :
    let last := now++[.run i]
    Running y l.tid (block (f.label+1) f.afterBody o.values o.store outer) ∧
      InvocationLedger l row last y [] [] ∧ ReturnedCall l root.key.entry last (some f.bytes) ∧
      EveryReceipt l last (allowanceBefore f+Budget.need f.bytes) ∧ HeapTrace c.call.mem.current replyRule rs ∧
      ∃ J, HeapAt l last J ∧ Receipts l last J (f.bytes::ns) k ∧
        HeapPost c o J callocScratch (some f.bytes) ∧ BytesKept c.call.mem o.store c.H.allocs ∧
        J.allocs=(if word o.values 0=0 then c.H.allocs else (word o.values 0,f.bytes)::c.H.allocs) ∧
        (word o.values 0≠0 → Readable o.store (word o.values 0) f.bytes ∧ Writable c.E.code o.store (word o.values 0) f.bytes) := by
  intro last
  have tail := initial.along walk locations suffix
  have inside := (tail.ledger.live root (List.mem_append_right _ (List.mem_singleton_self _))).inside
  obtain ⟨trace,J,charged,kept,allocs,access⟩ := callocResult (native.post inside log run ret) count width
  rw [count,width] at charged
  have post : HeapPost c o J callocScratch (some f.bytes) := charged
  have guard := post.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) saved)
  have next : u.step image=.next (block (f.label+1) f.afterBody o.values o.store outer) := by
    rw [ret.step,frames,Field.frames,Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),
      Thread.enter_of_func lookup]
    cases f <;> rfl
  obtain ⟨z,step,back,good⟩ := instrs.run_step next ag run i
  rw [go] at step
  cases step
  have reached := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  have state : atPrefix l last=y.machine := reached.2
  have store : o.store=(atPrefix l last).external :=
    (runningAt good back).1.trans (congrArg (fun s : KernelState => s.external) state.symm)
  obtain ⟨rax,rsp,pc⟩ := callerRegisters f good back
  rw [←state] at rax rsp pc
  have physical : (atDecision now x (.run i) y root).Physical l := by
    refine ⟨⟨⟨_,reached.1,rfl⟩,state ▸ back.current,state ▸ back.user,pc.trans caller.symm⟩,?_,?_⟩
    · exact rsp.symm.trans (post.returns.2.1.trans (congrArg (fun p : BitVec 64 => p+8) sp))
    · change (Machine.ThreadContext.capture (atPrefix l last)).RIP=
        memLoad (atPrefix l root.key.entry).external (reg (atPrefix l root.key.entry) .rsp) 64
      rw [pc,←sp,←input]
      exact saved.symm
  obtain ⟨ledger,receipt,bound⟩ := tail.close closed locations ag request ⟨i,u,o,rfl,run,ret⟩ go physical
  have paid := heapAtAnnotatedPop heap receipt store rax (env ▸ post.inv) post.dataBase post.charge
  exact ⟨back,ledger,receipt,bound,trace,J,paid,prior.fixed receipt heap.inv paid.inv (rax ▸ post.charge),
    post,kept,allocs,access⟩

end ProvableZdr.Llama2c.RunState.Machine
