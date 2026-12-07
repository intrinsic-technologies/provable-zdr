import ProvableZdr.Llama2c.RunState.Machine.BeforeExpiry
import ProvableZdr.Llama2c.RunState.Constructor.Walk

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- At an observed calloc entry the timer-shifted native call and the
    constructor's original field plan share the registers and the heap.
    The return extends the very same chronological sequence of grants. -/
theorem observedField {p v m H g w actual} (f : Field)
    (allocation : AllocationAt p f v m H g) (args : f.Args v w)
    (times : TimersExpired (f.pushed v m) actual) :
    ∃ tp keep, let c : HeapCall := ⟨⟨w,actual⟩,p.env,H,tp,keep⟩
      (callocSpec replyRule).pre c w actual ∧ c.call.ret=f.pc ∧
      ∀ o rs J, HeapTrace actual.current replyRule rs → HeapPost c o J callocScratch (some f.bytes) →
        BytesKept actual o.store H.allocs →
        J.allocs=(if word o.values 0=0 then H.allocs else (word o.values 0,f.bytes)::H.allocs) →
        (word o.values 0≠0 → Readable o.store (word o.values 0) f.bytes ∧ Writable p.env.code o.store (word o.values 0) f.bytes) →
        p.holds (f.label+1) o.values o.store J (g++[⟨f,word o.values 0,rs⟩]) := by
  obtain ⟨tp,keep,pre,back⟩ := allocation.admission w args
  let old : HeapCall := ⟨f.child v w m,p.env,H,tp,keep⟩
  change (callocSpec replyRule).pre old w old.call.mem at pre
  have history : TimersExpired old.call.mem actual := times
  have count : (word w 7).toNat=f.elements := by rw [args.count];cases f <;> decide
  have width : (word w 6).toNat=f.width := by rw [args.size];cases f <;> decide
  have product : (word w 7).toNat*(word w 6).toNat=f.bytes := by rw [count,width];rfl
  refine ⟨tp,keep,⟨preAtObservedStore (c:=old) history pre.1,heapReplyRule _⟩,?_,?_⟩
  · change memLoad actual (word w 4) 64=f.pc
    have same {a b : KernelData} (h : TimersExpired a b) : memLoad b (word w 4) 64=memLoad a (word w 4) 64 := by
      induction h with
      | refl => rfl
      | expire _ _ _ _ _ ih => exact ih
    exact (same times).trans (Field.childRet args allocation.room)
  · intro o rs J trace post kept allocs access
    have preSpace := pre.1.sys.space
    obtain ⟨sp,selected,_⟩ := preSpace
    have ret := heapPostBeforeExpiries history ⟨sp,selected⟩ post
    apply back o rs J
    · change HeapTrace old.call.mem.current replyRule rs
      rw [←history.memory.2.2.1]
      exact trace
    · change HeapPost old o J callocScratch (some ((word w 7).toNat*(word w 6).toNat))
      rw [product];exact ret
    · exact bytesBeforeExpiries history kept
    · exact allocs
    · exact access

end ProvableZdr.Llama2c.RunState.Machine
