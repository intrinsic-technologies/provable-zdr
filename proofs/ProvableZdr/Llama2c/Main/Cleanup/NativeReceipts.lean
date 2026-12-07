import ProvableZdr.Llama2c.Main.Cleanup.Receipts
import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Llama2c.Main.Cleanup.Released

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Mallocng

/-- Bind the native free post to the return observed on this decision prefix.
The heap witness, the filter on live blocks and the byte frame all come from
the same invocation. `CallCharge none` preserves the page count for any RAX. -/
theorem ofFree {l entered returned rule} {c : HeapCall} {o : CFG.Output Value KernelData Reg.count} {rs}
    (receipt : ReturnedCall l entered returned none)
    (env : c.E = heapEnv l) (entryMem : c.call.mem = (atPrefix l entered).external)
    (entrySp : c.call.rsp = reg (atPrefix l entered) .rsp)
    (entryPtr : word c.call.args 7 = reg (atPrefix l entered) .rdi)
    (returnMem : o.store = (atPrefix l returned).external)
    (tag : o.tag = some ⟨64,(Machine.ThreadContext.capture (atPrefix l returned)).RIP⟩)
    (post : (freeSpec rule).post c o rs) :
    ∃ J, Released l entered returned c.H J ∧
      J.allocs = c.H.allocs.filter (·.1 != reg (atPrefix l entered) .rdi) ∧
      BytesKept (atPrefix l entered).external (atPrefix l returned).external J.allocs := by
  obtain ⟨_, J, heap, allocs, kept⟩ := post
  have ret := congrArg (fun v : Value => v.get 64) (Option.some.inj (tag.symm.trans heap.returns.1))
  change (Machine.ThreadContext.capture (atPrefix l returned)).RIP = c.call.ret at ret
  rw [Call.ret,entryMem,entrySp] at ret
  exact ⟨J,⟨receipt,ret,env ▸ returnMem ▸ heap.inv,heap.dataBase,heap.charge⟩,
    entryPtr ▸ allocs,entryMem ▸ returnMem ▸ kept⟩

end ProvableZdr.Llama2c.Main.Cleanup.Released
