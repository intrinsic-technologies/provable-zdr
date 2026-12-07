import ProvableZdr.Llama2c.ChatLoop.TokenReceipt
import ProvableZdr.Llama2c.BuildTokenizer.EncodeAllocSite

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.BuildTokenizer.Encode
set_option maxRecDepth 16000

namespace EncodeNative

abbrev frames (a : Allocation) (outer : List (Frame KernelData)) :=
  Frame.call "encode" (a.label+1) (some ⟨64,a.guard⟩) :: outer

noncomputable abbrev mallocAt (a : Allocation) (c : Call) (w : Regs) (outer : List (Frame KernelData)) :
    Thread KernelData := ⟨"malloc",0,0,⟨w,Img.Fn.malloc.b0 Img.place_malloc,(a.child c w).mem⟩,frames a outer⟩

noncomputable abbrev returnedAt (a : Allocation) (o : X86Proofs.CFG.Output Value KernelData Reg.count)
    (outer : List (Frame KernelData)) : Thread KernelData :=
  ⟨"encode",a.label+1,0,⟨o.values,a.after Img.place_encode,o.store⟩,outer⟩

end EncodeNative

open EncodeNative

/-- Open the receipt from the physical RDI and saved PC at the nested malloc. -/
theorem encodeMallocStart {l ds c w outer} (a : Allocation)
    (entry : ThreadRel Img.instrs 0 (mallocAt a c w outer) (atPrefix l ds))
    (room : AllocRoom a c) (args : AllocArgs a c w) (canReturn : (a.child c w).Returnable)
    (top : (a.child c w).rsp.toNat+8 ≤ AddressSpace.userAddressLimit)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (current : (atPrefix l ds).external.current = some l.tid)
    (user : ∃ t, (atPrefix l ds).external.task? l.tid = some t ∧ t.phase = .user) :
    OpenHeapCall l ⟨ds,some a.size.toNat,a.guard⟩ ds := by
  obtain ⟨e,found,rip⟩ := entry.boundary.rip
  change Img.image.entry "malloc" = some e at found
  have link : Img.image.entry "malloc" = some ⟨Img.Fn.malloc.fn,Img.place_malloc⟩ := rfl
  cases Option.some.inj (found.symm.trans link)
  have arg : word w 7 = reg (atPrefix l ds) .rdi := congrArg (Value.get 64)
    (entry.boundary.at_knows 7 7 (by change (7,7) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have sp : (a.child c w).rsp = reg (atPrefix l ds) .rsp := congrArg (Value.get 64)
    (entry.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have mem : (a.child c w).mem = (atPrefix l ds).external := entry.store
  apply OpenHeapCall.start
  · refine ⟨0x40639d,⟨⟨ds,ex,rfl⟩,current,user,rip⟩,?_⟩
    simp [publicRequest,←arg,args.bytes]
  · change Word (atPrefix l ds) (reg (atPrefix l ds) .rsp) 8 a.guard.toNat
    rw [←sp]
    apply Main.BuildTokenizerSampler.wordOfLoad (mem ▸ canReturn.1) (by decide) top
    rw [←mem]
    exact a.returnWord room args

/-- Charge the native encode malloc at its physical pop. Scratch increments the
    encode counter and the sorted index adds its full request to the fixed list. -/
theorem encodeMallocReceipt {l ds es c w outer o I J tp keep ns k} (a : Allocation)
    (entry : ThreadRel Img.instrs 0 (mallocAt a c w outer) (atPrefix l ds))
    (back : ThreadRel Img.instrs 0 (returnedAt a o outer) (atPrefix l es))
    (room : AllocRoom a c) (args : AllocArgs a c w) (old : HeapAt l ds I)
    (prior : Receipts l ds I ns k)
    (hp : HeapPost ⟨a.child c w,heapEnv l,I,tp,keep⟩ o J)
    (inside : OpenHeapCall l ⟨ds,some a.size.toNat,a.guard⟩ es) (later : ds.length < es.length)
    (ex : (Ladder.trace P l.initial es).ending = .exhausted)
    (current : (atPrefix l es).external.current = some l.tid)
    (user : ∃ t, (atPrefix l es).external.task? l.tid = some t ∧ t.phase = .user) :
    ReturnedCall l ds es (some a.size.toNat) ∧ Main.BuildTokenizerSampler.poppedAt l ds es ∧ HeapAt l es J ∧
    (match a with
     | .scratch => Receipts l es J ns (k+1)
     | .index => Receipts l es J (512000 :: ns) k) := by
  obtain ⟨e,found,rip⟩ := back.boundary.rip
  change Img.image.entry "encode" = some e at found
  have link : Img.image.entry "encode" = some ⟨Img.Fn.encode.fn,Img.place_encode⟩ := rfl
  cases Option.some.inj (found.symm.trans link)
  have reached : AtPC l (atPrefix l es) a.guard := by
    refine ⟨⟨es,ex,rfl⟩,current,user,?_⟩
    cases a <;> exact rip
  have entrySP : (a.child c w).rsp = reg (atPrefix l ds) .rsp :=
    congrArg (Value.get 64) (entry.boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have finishSP : word o.values 4 = reg (atPrefix l es) .rsp :=
    congrArg (Value.get 64) (back.boundary.at_knows 4 4
      (by cases a
          · change (4,4) ∈ entryMap (Img.Fn.encode.live 3); decide +kernel
          · change (4,4) ∈ entryMap (Img.Fn.encode.live 46); decide +kernel)).2
  have result : word o.values 0 = reg (atPrefix l es) .rax :=
    congrArg (Value.get 64) (back.boundary.at_knows 0 0
      (by cases a
          · change (0,0) ∈ entryMap (Img.Fn.encode.live 3); decide +kernel
          · change (0,0) ∈ entryMap (Img.Fn.encode.live 46); decide +kernel)).2
  have startMem : (a.child c w).mem = (atPrefix l ds).external := entry.store
  have saved : memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64 = a.guard := by
    rw [←startMem,←entrySP]
    exact a.returnWord room args
  have popped : Main.BuildTokenizerSampler.poppedAt l ds es :=
    ⟨finishSP.symm.trans (hp.returns.2.1.trans (congrArg (fun p : BitVec 64 => p+8) entrySP)),
      reached.rip.trans saved.symm⟩
  have receipt := inside.close later ex reached popped
  have memory : o.store = (atPrefix l es).external := back.store
  have charge := hp.charge
  change Budget.CallCharge (some (word w 7).toNat) (word o.values 0) I J at charge
  rw [args.bytes,result] at charge
  have heap := heapAtAnnotatedPop old receipt memory rfl hp.inv hp.dataBase charge
  refine ⟨receipt,popped,heap,?_⟩
  cases a with
  | scratch => exact prior.encode receipt old.inv heap.inv charge
  | index => exact prior.fixed receipt old.inv heap.inv charge

end ProvableZdr.Llama2c.ChatLoop
