import ProvableZdr.Llama2c.CallLegs.RowReceipts
import ProvableZdr.Llama2c.Main.Cleanup.NativeReceipts
import ProvableZdr.Llama2c.Main.Cleanup.SamplerPre

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs Mallocng

def samplerKey (entered : List Decision) : HeapEntryKey :=
  ⟨entered,none,Cut.samplerFreed.pc⟩

/-- The first physical free at main's sampler call has request none and
the return word 0x40129d. Each decision taken from this entry is logged. -/
theorem pushSampler {l ds keys rowStart} (atFree : At l .freeSampler (atPrefix l ds))
    (log : RowReceiptLog l rowStart ds keys) (d : Decision) :
    OpenHeapCall l (samplerKey ds) ds ∧
    RowReceiptLog l rowStart (ds ++ [d]) (samplerKey ds :: keys) := by
  refine ⟨OpenHeapCall.start ⟨Cut.freeSampler.pc,atFree.1,?_⟩ atFree.2.1,RowReceiptLog.push (k:=samplerKey ds) log d⟩
  rfl

/-- At the first matching physical RET, the post of this native free supplies
the surviving heap, the filtered allocation list and bytes. The shared log
pops this entry even if other public invocations are still open. -/
theorem popSampler {l ds now keys rowStart I rs} {o : CFG.Output Value KernelData Reg.count}
    (before : HeapAt l ds I)
    (opened : OpenHeapCall l (samplerKey ds) now)
    (log : RowReceiptLog l rowStart now (samplerKey ds :: keys))
    (later : ds.length < now.length) (ex : (Ladder.trace P l.initial now).ending = .exhausted)
    (pc : AtPC l (atPrefix l now) Cut.samplerFreed.pc)
    (pop : BuildTokenizerSampler.poppedAt l ds now)
    (memory : o.store = (atPrefix l now).external)
    (tag : o.tag = some ⟨64,(Machine.ThreadContext.capture (atPrefix l now)).RIP⟩)
    (post : (freeSpec (HeapReply (some l.tid))).post (freeCallAt l I (atPrefix l ds)) o rs) :
    RowReceiptLog l rowStart now keys ∧ ∃ J, Released l ds now I J ∧ HeapAt l now J ∧
      J.allocs = I.allocs.filter (·.1 != reg (atPrefix l ds) .rdi) ∧
      BytesKept (atPrefix l ds).external (atPrefix l now).external J.allocs := by
  have ret := opened.close later ex pc pop
  obtain ⟨J,paid,allocs,bytes⟩ := Released.ofFree ret rfl rfl (freeCallAt_rsp l I _)
    (freeCallAt_rdi l I _) memory tag post
  exact ⟨log.pop ret pop,J,paid,paid.heap before,allocs,bytes⟩

end ProvableZdr.Llama2c.Main.Cleanup
