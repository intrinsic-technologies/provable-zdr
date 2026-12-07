import ProvableZdr.Llama2c.Calls.HeapWrites
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

namespace ProvableZdr.Llama2c.RunState
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio

/-- The main-frame object can start above the allocator's outer RSP. A
    byte-range containment covers both that object and the lower local slots. -/
theorem safeWithin {E H tp keep m rsp below above r} (heap : HeapHere E H tp keep m rsp below above)
    (part : Within r (windowRange rsp below above)) : HeapSafe H tp r := by
  have all := heap.windowSafe (x:=windowRange rsp below above) ⟨below, Nat.le_refl _, Nat.le_refl _, rfl⟩
  have self (y : Range) : Within y y := ⟨Nat.le_refl _,Nat.le_refl _⟩
  exact ⟨Nat.le_trans part.2 all.1, fun f hf => NumDisjoint.within (self _) part (all.2.1 f hf),
    NumDisjoint.within (self _) part all.2.2⟩

private theorem foreignOff {E H H' r} (old : OffHeapRange H r) (wf : HeapWF E H')
    (foreign : FileHeap.Foreign E r.1 r.2) : OffHeapRange H' r := by
  obtain ⟨x,member,lo,hi⟩ := foreign
  exact ⟨old.low,fun region hr => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩
    (wf.regionsForeign region hr x member),old.ctx,old.statics⟩

/-- Reconstruct the same allocator window and protected ranges at the actual
    post-store, for arbitrary scratch depth. A still-live weight rules out
    mallocng's uninitialized state on the next calloc. -/
theorem heapAfter {c : HeapCall} {o H' depth request rsp below above}
    (h : HeapHere c.E c.H c.tp c.keep c.call.mem rsp below above) (post : HeapPost c o H' depth request)
    (eqCode : c.E.code=Img.code) (codeForeign : ∀ a∈c.E.code, FileHeap.Foreign c.E a.1 1)
    (stack : FileHeap.Foreign c.E (rsp-BitVec.ofNat 64 below) (below+above))
    (tls : FileHeap.Foreign c.E c.tp 8) (errno : FileHeap.Foreign c.E (errnoAddr c.tp) 4)
    (live : ∃ p n, (p,n)∈H'.allocs) :
    HeapHere c.E H' c.tp c.keep o.store rsp below above := by
  have short : FileHeap.Foreign c.E (rsp-BitVec.ofNat 64 below) below := by
    obtain ⟨x,hx,lo,hi⟩ := stack; exact ⟨x,hx,lo,by omega⟩
  have wr := h.window.write
  rw [←eqCode] at wr
  have wr' := FileHeap.foreignWritable h.inv post short wr codeForeign
  rw [eqCode] at wr'
  obtain ⟨p,n,owned⟩ := live
  refine ⟨⟨h.window.low,h.window.high, FileHeap.foreignReadable h.inv post stack h.window.read,wr',post.inj⟩,
    post.inv,post.sys,post.errno,h.tpOut,foreignOff h.stackOff post.inv.1 stack,
    foreignOff h.tpOff post.inv.1 tls,foreignOff h.errnoOff post.inv.1 errno,
    fun z => (initOfAlloc post.inv owned z).elim,?_,?_⟩
  · intro r hr
    exact ⟨(post.keepAfterAtLeastOne r hr).1,(h.keepOff r hr).2⟩
  · exact fun r hr => (post.keepAfterAtLeastOne r hr).2

end ProvableZdr.Llama2c.RunState
