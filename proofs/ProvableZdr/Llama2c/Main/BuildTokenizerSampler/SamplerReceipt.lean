import ProvableZdr.Llama2c.CallLegs.RowReceipts
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerPost
import ProvableZdr.Llama2c.Main.LegPlans.Sites

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng

def samplerKey (ds : List Decision) : HeapEntryKey := ⟨ds,some 256000,0x401240⟩

theorem samplerOpen {l ds} (entry : At l .sampler (atPrefix l ds)) :
    OpenHeapCall l (samplerKey ds) ds := by
  apply OpenHeapCall.start
  · refine ⟨0x40639d,entry.1,?_⟩
    simp only [samplerKey,publicRequest,ite_true,entry.2.1.2]
    rfl
  · exact entry.2.1.1

theorem samplerReturnAddress {l H s} (slot : SamplerSlot l H s) (entry : At l .sampler s) :
    memLoad s.external (reg s .rsp) 64=0x401240 := by
  have addr : reg s .rsp=(reg s .rsp+8+968)-976 := by bv_normalize
  have window := slot.1.heap.window
  have rd := window.readAt (k:=976) (n:=8) (by decide) (by decide)
  have top := slot.1.top
  have pos := window.at_ (by decide : 976≤32712)
  change (reg s .rsp+8+968).toNat+56≤AddressSpace.userAddressLimit at top
  change ((reg s .rsp+8+968)-976).toNat=(reg s .rsp+8+968).toNat-976 at pos
  apply loadOfWord (addr ▸ rd) (by decide) _ entry.2.1.1 (by decide)
  rw [addr,pos]; omega

/-- Physical registers supplied by the native return to main block 21. -/
theorem samplerBackRegisters {o outer z} (back : ThreadRel Img.instrs 0 (LegPlans.Site.sampler.back o outer) z) :
    (Machine.ThreadContext.capture z).RIP = 0x401240 ∧ reg z .rsp=word o.values 4 ∧ reg z .rax=word o.values 0 := by
  obtain ⟨entry,found,rip⟩ := back.boundary.rip
  have main : Img.image.entry "main" = some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  change Img.image.entry "main" = _ at found
  cases Option.some.inj (found.symm.trans main)
  have sp := (back.boundary.at_knows 4 4 (by change (4,4)∈entryMap (Img.Fn.main.live 21); decide +kernel)).2
  have ax := (back.boundary.at_knows 0 0 (by change (0,0)∈entryMap (Img.Fn.main.live 21); decide +kernel)).2
  exact ⟨rip,(congrArg (Value.get 64) sp).symm,(congrArg (Value.get 64) ax).symm⟩

/-- Seal the open sampler call at the native successor of RET. The physical RIP,
RSP and RAX are projected from main block 21, and the native post pays for the
same entry and return recorded in the composition ledger. -/
theorem samplerReceiptAtReturn {l ds es H o rs outer}
    (entry : At l .sampler (atPrefix l ds)) (cut : CutState l .sampler ds H)
    (openCall : OpenHeapCall l (samplerKey ds) es) (later : ds.length<es.length)
    (ex : (Ladder.trace P l.initial es).ending=.exhausted)
    (current : (atPrefix l es).external.current = some l.tid)
    (user : ∃ t, (atPrefix l es).external.task? l.tid=some t ∧ t.phase=.user)
    (back : ThreadRel Img.instrs 0 (LegPlans.Site.sampler.back o outer) (atPrefix l es))
    (post : (mallocSpec (HeapReply (some l.tid))).post (heapCallAt l H (atPrefix l ds)) o rs) :
    ReturnedCall l ds es (some 256000) ∧ poppedAt l ds es ∧ AtPC l (atPrefix l es) 0x401240 ∧
      ∃ J, HeapPost (heapCallAt l H (atPrefix l ds)) o J ∧ HeapAt l es J ∧ BudgetAt l .samplerBack J := by
  let s := atPrefix l ds
  have slot : SamplerSlot l H s := cut.extra.1
  obtain ⟨J,hp,paid,_⟩ := samplerPost entry slot post
  obtain ⟨rip,sp,ax⟩ := samplerBackRegisters back
  have reached : AtPC l (atPrefix l es) 0x401240 := ⟨⟨es,ex,rfl⟩,current,user,rip⟩
  have load := samplerReturnAddress slot entry
  have pop : poppedAt l ds es :=
    ⟨sp.trans (hp.returns.2.1.trans (congrArg (fun p : BitVec 64 => p+8) (heapCallAt_rsp l H s))),rip.trans load.symm⟩
  have ret := openCall.close later ex reached pop
  have mem : o.store=(atPrefix l es).external := back.store
  have account := samplerPaid cut.heap cut.budget ret (mem ▸ hp.inv) hp.dataBase (ax.symm ▸ paid)
  exact ⟨ret,pop,reached,J,hp,account⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
