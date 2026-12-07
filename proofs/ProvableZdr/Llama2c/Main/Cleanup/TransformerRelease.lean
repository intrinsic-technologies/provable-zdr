import ProvableZdr.Llama2c.Main.Cleanup.TransformerOrdinals
import ProvableZdr.Llama2c.Main.Cleanup.SamplerPost
import ProvableZdr.Llama2c.Main.Cleanup.Receipts

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls Musl.Stdio

private theorem afterOff {l m H J r} (prior : OffHeapRange H r) (inv : HeapInv (heapEnv l) m J)
    (part : FileHeap.Foreign (heapEnv l) r.1 r.2) : OffHeapRange J r := by
  obtain ⟨a,mem,lo,hi⟩ := part
  exact ⟨prior.low,fun g h => Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
    ⟨lo,hi⟩ (inv.1.regionsForeign g h a mem),prior.ctx,prior.statics⟩

/-- After each nested release the remaining calls can reuse the same
    stack geometry, even after the last live allocation has been removed. -/
theorem heapAfterFree {l H J s base keep} {d : Call} {o} (res : Resources l s base)
    (old : HeapHere (heapEnv l) H 0x418078 keep d.mem (base+968) 32712 56)
    (warm : H.ctx.initDone≠0)
    (post : HeapPost ⟨d,heapEnv l,H,0x418078,keep⟩ o J freeScratch none) :
    HeapHere (heapEnv l) J 0x418078 keep o.store (base+968) 32712 56 := by
  let c : HeapCall := ⟨d,heapEnv l,H,0x418078,keep⟩
  have small : FileHeap.Foreign (heapEnv l) (base+968-32712) 32712 := by
    obtain ⟨r,mem,lo,hi⟩ := res.foreignStack
    exact ⟨r,mem,lo,Nat.le_trans (Nat.add_le_add_left (by decide : 32712≤32712+56) _) hi⟩
  have tls : (0x418060,0x150) ∈ (heapEnv l).foreign :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have flag : J.ctx.initDone≠0 := post.free_initDone warm
  refine ⟨⟨old.window.low,old.window.high,
    FileHeap.foreignReadable (c:=c) old.inv post res.foreignStack old.window.read,
    FileHeap.foreignWritable (c:=c) old.inv post small old.window.write (mainCodeForeign l),post.inj⟩,
    post.inv,post.sys,post.errno,old.tpOut,afterOff old.stackOff post.inv res.foreignStack,
    afterOff old.tpOff post.inv ⟨_,tls,by decide,by decide⟩,
    afterOff old.errnoOff post.inv ⟨_,tls,by decide,by decide⟩,
    fun cold => (flag cold).elim,fun r hr => ⟨(post.keepAfterAtLeastOne r hr).1,(old.keepOff r hr).2⟩,
    fun r hr => (post.keepAfterAtLeastOne r hr).2⟩

/-- The returned allocator post and its actual zero-charge receipt give
    the next physical heap. The descriptor and FILE state can still have
    an arbitrary history of expiries in unreachable timer descriptions. -/
theorem afterRelease {l s tid finish ds H J base keep d o} (res : Resources l s base)
    (before : HeapAt l ds H)
    (here : HeapHere (heapEnv l) H 0x418078 keep (Call.mem d) (base+968) 32712 56)
    (warm : H.ctx.initDone≠0)
    (entryMem : d.mem=(atPrefix l ds).external)
    (current : (atPrefix l ds).external.current=some tid)
    (timers : Llama2c.ReachableTimersQuiet (atPrefix l ds) tid)
    (receipt : ReturnedCall l ds finish none)
    (pc : (Machine.ThreadContext.capture (atPrefix l finish)).RIP =
      memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64)
    (memory : (atPrefix l finish).external=o.store)
    (post : HeapPost ⟨d,heapEnv l,H,0x418078,keep⟩ o J freeScratch none) :
    HeapAt l finish J ∧
    HeapHere (heapEnv l) J 0x418078 keep o.store (base+968) 32712 56 ∧
    J.dataPages=H.dataPages ∧ J.ctx.initDone≠0 ∧ Free.ReturnTimers o.store tid := by
  have released : Released l ds finish H J :=
    ⟨receipt,pc,memory ▸ post.inv,post.dataBase,post.charge⟩
  have frame : KernelKept (atPrefix l ds).external o.store := entryMem ▸ post.frame.kernel
  exact ⟨released.heap before,heapAfterFree res here warm post,post.charge,post.free_initDone warm,
    Free.ReturnTimers.ofHeap current timers frame⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
