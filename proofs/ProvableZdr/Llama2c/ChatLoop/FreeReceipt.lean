import ProvableZdr.Llama2c.ChatLoop.TokenReceipt

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- Both encode and chat tail-jump to free. The receipt uses the original
    caller's saved word as its return PC at the physical free entry. -/
theorem tailFreeStart {l ds} (c : Call) (stack : List (Frame KernelData))
    (entry : ThreadRel Img.instrs 0
      (⟨"free",0,0,⟨c.args,Img.Fn.free.b0 Img.place_free,c.mem⟩,stack⟩ : Thread KernelData) (atPrefix l ds))
    (ready : c.Returnable) (top : c.rsp.toNat+8 ≤ AddressSpace.userAddressLimit)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (current : (atPrefix l ds).external.current = some l.tid)
    (user : ∃ t, (atPrefix l ds).external.task? l.tid = some t ∧ t.phase = .user) :
    OpenHeapCall l ⟨ds,none,c.ret⟩ ds := by
  obtain ⟨e,found,rip⟩ := entry.boundary.rip
  change Img.image.entry "free" = some e at found
  have linked : Img.image.entry "free" = some ⟨Img.Fn.free.fn,Img.place_free⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  have sp : c.rsp = reg (atPrefix l ds) .rsp := congrArg (Value.get 64)
    (entry.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.free.live 0); decide +kernel)).2
  have store : c.mem = (atPrefix l ds).external := entry.store
  apply OpenHeapCall.start
  · refine ⟨0x406127,⟨⟨ds,ex,rfl⟩,current,user,rip⟩,?_⟩
    simp [publicRequest]
  · change Word (atPrefix l ds) (reg (atPrefix l ds) .rsp) 8 c.ret.toNat
    rw [←sp]
    apply Main.BuildTokenizerSampler.wordOfLoad (store ▸ ready.1) (by decide) top
    rw [←store]
    rfl

/-- The physical first RET of free updates the heap and preserves both
    counters for the selected history, independent of its return register. -/
theorem tailFreeReceipt {l ds es c o I J tp keep ns k}
    (old : HeapAt l ds I) (prior : Receipts l ds I ns k)
    (hp : HeapPost ⟨c,heapEnv l,I,tp,keep⟩ o J freeScratch none)
    (inside : OpenHeapCall l ⟨ds,none,c.ret⟩ es) (later : ds.length < es.length)
    (ex : (Ladder.trace P l.initial es).ending = .exhausted) (back : AtPC l (atPrefix l es) c.ret)
    (pop : Main.BuildTokenizerSampler.poppedAt l ds es) (store : o.store = (atPrefix l es).external) :
    ReturnedCall l ds es none ∧ HeapAt l es J ∧ Receipts l es J ns k := by
  have receipt := inside.close later ex back pop
  have charge : Budget.CallCharge none (reg (atPrefix l es) .rax) I J := hp.charge
  have heap := heapAtAnnotatedPop old receipt store rfl hp.inv hp.dataBase charge
  exact ⟨receipt,heap,prior.free receipt old.inv heap.inv charge⟩

end ProvableZdr.Llama2c.ChatLoop
