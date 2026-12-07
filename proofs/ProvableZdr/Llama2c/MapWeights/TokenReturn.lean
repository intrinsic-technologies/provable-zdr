import ProvableZdr.Llama2c.MapWeights.EntryRegisters
import ProvableZdr.Llama2c.MapWeights.TokensSite

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- Reconstruct the mapper continuation using the heap from the physical first RET. -/
theorem AtTokens.physicalCallOut {p v m w s o rs J y} (at_ : AtTokens p v m) (r : Ready p)
    (args : Allocation.Args (.descriptor .tokens) v w)
    (callee : Allocation.CalleeAt (.descriptor .tokens) v m w)
    (trace : HeapTrace ((Allocation.descriptor .tokens).pushed v m).current replyRule rs)
    (post : HeapPost ⟨(Allocation.descriptor .tokens).child v w m,p.env,p.initial,p.tp,callKeep p⟩ o J 720 (some 16))
    (kept : BytesKept ((Allocation.descriptor .tokens).pushed v m) o.store p.initial.allocs)
    (outcome : (word o.values 0 = 0 ∧ J.allocs = p.initial.allocs) ∨
      NewAlloc p.env o.store p.initial J (word o.values 0) 16)
    (ag : Agrees Img.instrs.lifting y)
    (run : Running y p.tid (block 3 (Img.Fn.memory_map_weights.b3 π) o.values o.store s))
    (only : OnlyTask y.machine p.tid) : CallOut p [] p.initial (.descriptor .tokens) v m w o rs J := by
  apply (at_.mallocAdmission r args callee).2 o rs J trace post kept
  · rcases outcome with ⟨null,old⟩ | ⟨nz,new_,_⟩
    · simpa only [ite_eq_left null] using old
    · rw [if_neg nz]
      exact new_
  · intro nz
    rcases outcome with ⟨null,_⟩ | ⟨_,_,rd,wr⟩
    · exact (nz null).elim
    · exact ⟨rd,wr⟩
  · exact Allocation.taskAtReturn (a := .descriptor .tokens) ag run only

end ProvableZdr.Llama2c.MapWeights
