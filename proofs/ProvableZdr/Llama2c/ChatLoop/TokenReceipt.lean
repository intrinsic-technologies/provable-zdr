import ProvableZdr.Llama2c.CallLegs.AnnotatedCall
import ProvableZdr.Llama2c.ChatLoop.Alloc.MallocEntry
import ProvableZdr.Llama2c.Img.Instrs
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.ChatLoop
open Spec X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs

/-- At the initial 4,608-byte token allocation the lifted registers and the
    return word pushed by chat identify the receipt on the physical prefix. -/
theorem tokenReceiptStart {l ds c outer} {x : State Img.image}
    (rel : ThreadRel Img.instrs 0 (Alloc.atMalloc c outer) x.machine)
    (current : Running x l.tid (Alloc.atMalloc c outer))
    (state : x.machine = atPrefix l ds)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (room : Alloc.Room c) (top : (Alloc.sp c-8).toNat+8 ≤ AddressSpace.userAddressLimit) :
    OpenHeapCall l ⟨ds,some 4608,Alloc.pc⟩ ds := by
  obtain ⟨e,found,rip⟩ := rel.boundary.rip
  change Img.image.entry "malloc" = some e at found
  have link : Img.image.entry "malloc" = some ⟨Img.Fn.malloc.fn,Img.place_malloc⟩ := rfl
  cases Option.some.inj (found.symm.trans link)
  have a := (rel.boundary.at_knows 7 7 (by change (7,7) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have b := (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have arg : reg x.machine .rdi = 4608 := (congrArg (Value.get 64) a).symm
  have rsp : reg x.machine .rsp = Alloc.sp c-8 := by
    have h : reg x.machine .rsp = Alloc.bottom c+1024 := (congrArg (Value.get 64) b).symm
    rw [h]; unfold Alloc.sp; bv_omega
  have pos : Alloc.sp c-8 = Alloc.bottom c+1024 := by unfold Alloc.sp; bv_omega
  have stored : Alloc.stored c = x.machine.external := rel.store
  have view := room.ofSpace (Alloc.frame c).space
  have read : Readable (Alloc.stored c) (Alloc.sp c-8) 8 := pos ▸ view.readAt 1024 8 (by decide) (by decide)
  have word := Main.BuildTokenizerSampler.wordOfLoad (s:=x.machine) (stored ▸ read) (by decide) top
    (stored ▸ (Alloc.locals room).2)
  apply OpenHeapCall.start
  · refine ⟨0x40639d, ?_, ?_⟩
    · rw [←state]
      exact ⟨⟨ds,ex,state.symm⟩,current.current,current.user,rip⟩
    · simp [publicRequest,←state,arg]
  · change Word (atPrefix l ds) (reg (atPrefix l ds) .rsp) 8 Alloc.pc.toNat
    rwa [←state,rsp]

/-- Consume the physical entry decision once. The saved stack pointer
    excludes a pop at the entry prefix itself. -/
theorem tokenReceiptPush {l ds start keys} (log : RowReceiptLog l start ds keys)
    (opened : OpenHeapCall l ⟨ds,some 4608,Alloc.pc⟩ ds) (d : Decision) :
    OpenHeapCall l ⟨ds,some 4608,Alloc.pc⟩ (ds ++ [d]) ∧
      RowReceiptLog l start (ds ++ [d]) (⟨ds,some 4608,Alloc.pc⟩ :: keys) := by
  refine ⟨opened.step d ?_, RowReceiptLog.push (k := ⟨ds,some 4608,Alloc.pc⟩) log d⟩
  intro popped
  have sp := popped.1
  bv_omega

theorem tokenAtCaller {l : Launch} {es outer} {o : X86Proofs.CFG.Output Value KernelData Reg.count}
    (back : ThreadRel Img.instrs 0 (Alloc.resumed o.values o.store outer) (atPrefix l es))
    (ex : (Ladder.trace P l.initial es).ending = .exhausted)
    (current : (atPrefix l es).external.current = some l.tid)
    (user : ∃ t, (atPrefix l es).external.task? l.tid = some t ∧ t.phase = .user) :
    AtPC l (atPrefix l es) Alloc.pc := by
  obtain ⟨e,found,rip⟩ := back.boundary.rip
  change Img.image.entry "chat" = some e at found
  have linked : Img.image.entry "chat" = some ⟨Img.Fn.chat.fn,Img.place_chat⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  exact ⟨⟨es,ex,rfl⟩,current,user,rip⟩

set_option maxRecDepth 16000 in
/-- Close the token allocation at the first physical return to chat block 2.
    The charge and heap invariant come from this native allocator return. -/
theorem tokenReceiptReturn {l ds es c outer o I J tp keep}
    (entered : ThreadRel Img.instrs 0 (Alloc.atMalloc c outer) (atPrefix l ds))
    (back : ThreadRel Img.instrs 0 (Alloc.resumed o.values o.store outer) (atPrefix l es))
    (room : Alloc.Room c) (old : HeapAt l ds I)
    (hp : Mallocng.HeapPost ⟨Alloc.call c,heapEnv l,I,tp,keep⟩ o J)
    (inside : OpenHeapCall l ⟨ds,some 4608,Alloc.pc⟩ es) (later : ds.length < es.length)
    (ex : (Ladder.trace P l.initial es).ending = .exhausted)
    (current : (atPrefix l es).external.current = some l.tid)
    (user : ∃ t, (atPrefix l es).external.task? l.tid = some t ∧ t.phase = .user) :
    ReturnedCall l ds es (some 4608) ∧ Main.BuildTokenizerSampler.poppedAt l ds es ∧ HeapAt l es J := by
  have reached := tokenAtCaller (o := o) back ex current user
  have entrySP : (Alloc.call c).rsp = reg (atPrefix l ds) .rsp :=
    congrArg (Value.get 64) (entered.boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have finishSP : word o.values 4 = reg (atPrefix l es) .rsp :=
    congrArg (Value.get 64) (back.boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Img.Fn.chat.live 2); decide +kernel)).2
  have result : word o.values 0 = reg (atPrefix l es) .rax :=
    congrArg (Value.get 64) (back.boundary.at_knows 0 0
      (by change (0,0) ∈ entryMap (Img.Fn.chat.live 2); decide +kernel)).2
  have startMem : Alloc.stored c = (atPrefix l ds).external := entered.store
  have retWord : memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64 = Alloc.pc := by
    rw [←startMem,←entrySP]
    have sp : (Alloc.call c).rsp = Alloc.sp c-8 := by
      change Alloc.bottom c+1024 = Alloc.bottom c+1032-8; bv_omega
    rw [sp]
    exact (Alloc.locals room).2
  have popped : Main.BuildTokenizerSampler.poppedAt l ds es :=
    ⟨finishSP.symm.trans (hp.returns.2.1.trans (congrArg (fun p : BitVec 64 => p+8) entrySP)),
      reached.rip.trans retWord.symm⟩
  have receipt := inside.close later ex reached popped
  have memory : o.store = (atPrefix l es).external := back.store
  exact ⟨receipt,popped,heapAtAnnotatedPop old receipt memory result hp.inv hp.dataBase hp.charge⟩

end ProvableZdr.Llama2c.ChatLoop
