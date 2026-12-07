import ProvableZdr.Llama2c.ChatLoop.SelectedLedger
import ProvableZdr.Llama2c.ChatLoop.LastPutchar
import ProvableZdr.Llama2c.Main.Cleanup.FreeLog

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior Main.Cleanup Musl.Stdio

private theorem exhaustedAtRoot {l ds start stack now x}
    (path : AllocatorInterior l Img.instrs ds start stack now x) :
    (Ladder.trace Spec.P l.initial ds).ending = .exhausted := by
  induction path with
  | entryState ex _ => exact ex
  | step _ _ _ ih => exact ih

/-- Select the heap of the final free from its native first-return post.
    Its exact owner supplies the teardown record. All repeated visits to
    free's entry close at this return, including scheduler and timer aliases. -/
theorem normalAfterNativeFree {l row ds H0 H c v m tokens visits} {start x y : State Img.image}
    {outer now u out i}
    (cut : CutState l .chat row H0) (here : Here Concrete.carry l .chat (atPrefix l row))
    (persistent : ChatPersistent l (atPrefix l row) m)
    (owner : MainHeapState l (atPrefix l row) m H)
    (stdio : PipeStdioInv l (Musl.Stdio.FileHeap.owns H) [] { l.initial with external := m })
    (tail : Output.Epilogue.Tail (chatCaller (atPrefix l row)) c v m tokens)
    (df : c.args[22].get 1 = 0)
    (allocated : (tokens,4608) ∈ H.allocs)
    (array : memLoad m (Alloc.sp (chatCaller (atPrefix l row)) + 8) 64 = tokens)
    (ledger : ChatLedgerAt l ds H ([256000,4608] ++ if visits = 0 then [] else [512000]).reverse visits)
    (bounded : visits ≤ 512) (before : WalkReceipts l ds row ds)
    (atStart : atPrefix l ds = start.machine) (kernel : KernelFacts l (atPrefix l ds))
    (ag : Agrees Img.instrs.lifting start) (only : OnlyTask start.machine l.tid) :
    let stack := Frame.call "main" 26 (some ⟨64,0x401293⟩) :: outer
    let t : Thread KernelData := ⟨"free",0,0,⟨c.args,Img.Fn.free.b0 Img.place_free,c.mem⟩,stack⟩
    let finish := now ++ [.run i]
    Running start l.tid t → AllocatorInterior l Img.instrs ds start stack now x →
    Running x l.tid u → ReturnThread Img.image stack out u →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    Agrees Img.instrs.lifting y →
    Running y l.tid (⟨"main",26,0,⟨out.values,Img.Fn.main.b26 Img.place_main,out.store⟩,outer⟩ : Thread KernelData) →
    Spec.Llama2c.Safe l.initial y.machine l.tid l.ports →
    ∃ J t' sorted, Public.MainFrame (heapEnv l) l.ports.model 0x418078 J out t' sorted ∧
      HeapAt l finish J ∧ WalkReceipts l finish row finish ∧ BudgetAt l .chatBack J := by
  intro stack t finish started inside active ret go endAg atMain safe
  let call : HeapCall := ⟨c,heapEnv l,H,0x418078,chatFinalKeep (atPrefix l row)⟩
  have initial := running_relation ag started
  have store : c.mem = start.machine.external := initial.store
  have pre0 := freeHeapPre_of_mainHeap cut here persistent owner stdio tail df
  have pre : (freeSpec replyRule).pre call c.args start.machine.external := by
    rw [←store]
    exact ⟨pre0,.inr ⟨4608,tail.arg.symm ▸ allocated⟩,heapReplyRule _⟩
  have entered : Thread.enterFn Img.image "free" c.args start.machine.external stack = some t := by
    rw [←store,Thread.enterFn_of_func (show Img.image.func "free" = some (Img.Fn.free.ir Img.place_free) from rfl)]
    rfl
  have rootRel := atStart ▸ initial
  have rootSP : c.rsp = reg (atPrefix l ds) .rsp := congrArg (Value.get 64)
    (rootRel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.free.live 0); decide +kernel)).2
  have pc : c.ret = 0x401293 := tail.ret.trans (chatEntryReturnWord cut here)
  have rootStore : c.mem = (atPrefix l ds).external := rootRel.store
  have rspNat : c.rsp.toNat = (mainBase (atPrefix l row) + 968).toNat - 976 := by
    rw [tail.stack,chatCaller_rsp]
    have eqn (s : KernelState) : reg s .rsp = (mainBase s + 968) - BitVec.ofNat 64 976 := by
      unfold mainBase; generalize reg s .rsp = r; bv_omega
    rw [eqn]
    exact persistent.window.at_ (by decide)
  have slot : ChatSlot l H0 (atPrefix l row) := cut.extra
  have top := slot.locals.top
  have winLow := persistent.window.low
  have stackBase := persistent.layout.stackBase
  have low : c.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit := by omega
  have room : (reg (atPrefix l ds) .rsp).toNat + 8 < 2^64 := by
    rw [←rootSP]; exact Nat.lt_of_le_of_lt low (by decide)
  have floor : 0x401100 ≤ (reg start.machine .rsp).toNat := by
    rw [←atStart,←rootSP]; omega
  have rootPC : AtPC l (atPrefix l ds) 0x406127 := by
    obtain ⟨e,found,rip⟩ := rootRel.boundary.rip
    change Img.image.entry "free" = some e at found
    cases Option.some.inj (found.symm.trans (show Img.image.entry "free" = some ⟨Img.Fn.free.fn,Img.place_free⟩ from rfl))
    exact ⟨⟨ds,exhaustedAtRoot inside,rfl⟩,
      atStart ▸ started.current,atStart ▸ started.user,rip⟩
  have key : FreeEntryAt l 0x401293 ds ds := by
    refine ⟨rootPC,rfl,?_⟩
    rw [←rootSP]
    apply Main.BuildTokenizerSampler.wordOfLoad (s := atPrefix l ds) (rootStore ▸ pre0.ret.1) (by decide) low
    rw [←rootStore]
    exact pc
  obtain ⟨_,_,staged,_,_⟩ := kernel.staged
  have sockets : ∀ id, start.machine.external.socket? id = none := atStart ▸ kernel.socketAbsent
  have zombies : NoExternalZombie start.machine.external := atStart ▸ staged.zombies
  obtain ⟨facts,native,_⟩ := freeAtEntry replyRule l ds start stack call c.args t pre entered ag started only floor sockets zombies
  have pcs : FreeInteriorPC l ds start stack := free_interiorPC replyRule l ds start stack call c.args t pre entered ag started only floor sockets zombies
  have wrapper : WrapperIdentity 0x406127 l ds start stack := free_wrapperIdentity replyRule l ds start stack call c.args t pre entered ag started only floor sockets zombies
  have tickets := FreeLog.atReturn key facts.stackBound room
    (FreeEntryAt.ofWrapper key (FreePCExclusion.ofInterior pcs) wrapper) inside active ret go
  obtain ⟨rs,replies⟩ := interiorReplies inside
  obtain ⟨_,J,hp,allocs,kept⟩ := native.post inside replies active ret
  obtain ⟨tab,sorted,data⟩ := mainData_afterTokenFree cut persistent owner tail allocated array hp
    (by simpa only [call,tail.arg] using allocs) kept
  have frame : Public.MainFrame (heapEnv l) l.ports.model 0x418078 J out tab sorted :=
    ⟨data,hp.errno,(congrArg Prod.fst hp.returns.2.2.2.2.2.2.2.2).trans pre0.fs⟩
  have completed := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  let ticket : InvocationReturn := ⟨freeInvocation ds start stack 0x401293,now,x,.run i,y⟩
  have first := tickets.first ticket List.mem_cons_self
  have open_ := first.live.opened.stepOfStackBound (.run i) (first.live.bound inside) room
  have span := first.live.opened.span
  have later : ds.length < finish.length := by
    have le : ds.length ≤ now.length := span.length_le
    simp only [finish,List.length_append,List.length_singleton]; omega
  have machine : atPrefix l finish = y.machine := completed.2
  have back := machine ▸ running_relation endAg atMain
  obtain ⟨ns,k,prior⟩ := ledger.1.history
  obtain ⟨atBack,pop,_,heap,_,_⟩ := frame.paidAtMainReturn rootRel back ledger.1 prior hp
    (by rw [pc]; exact open_) later completed.1 pc (machine ▸ safe)
    (machine ▸ atMain.current) (machine ▸ atMain.user)
  obtain ⟨_,closed⟩ := tickets.seal ⟨atBack.1,pop⟩
  obtain ⟨mid,built,setup,pieces,priorCalls⟩ := ledger.2
  exact ⟨J,tab,sorted,frame,heap,(before.extendFinish (span.trans (List.prefix_append now [.run i]))).append closed.receipts,
    visits,bounded,mid,built,setup,pieces,priorCalls.free hp.charge⟩

end ProvableZdr.Llama2c.ChatLoop
