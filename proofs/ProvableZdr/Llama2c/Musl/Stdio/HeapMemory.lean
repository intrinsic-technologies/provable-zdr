import ProvableZdr.Llama2c.Musl.Stdio.Heap

namespace ProvableZdr.Llama2c.Musl.Stdio.FileHeap
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A caller range inside an allocator-foreign region (image, stack or TLS). -/
def Foreign (E : Mallocng.HeapEnv) (p : Ptr) (n : Nat) : Prop :=
  ∃ r ∈ E.foreign, r.1.toNat≤p.toNat ∧ p.toNat+n≤r.1.toNat+r.2

theorem offHeap {c : Mallocng.HeapCall} {o H' p n entry depth request} (old : Mallocng.HeapInv c.E entry c.H)
    (post : Mallocng.HeapPost c o H' depth request) (f : Foreign c.E p n) (i : Nat) (hi : i<n) :
    Mallocng.OffHeap c.H H' (p.toNat+i) := by
  obtain ⟨r,fixed,lo,top⟩ := f
  intro region hr
  have apart : NumDisjoint region.range r := by
    rcases List.mem_append.mp hr with h|h
    · exact old.1.regionsForeign region h r fixed
    · exact post.inv.1.regionsForeign region h r fixed
  change region.base.toNat+region.len≤r.1.toNat ∨ r.1.toNat+r.2≤region.base.toNat at apart
  omega

theorem foreignReadable {c : Mallocng.HeapCall} {o H' p n entry depth request} (old : Mallocng.HeapInv c.E entry c.H)
    (post : Mallocng.HeapPost c o H' depth request) (f : Foreign c.E p n) (rd : Readable c.call.mem p n) : Readable o.store p n := by
  refine ⟨rd.1,?_⟩
  intro i hi
  obtain ⟨mapping,found,perm⟩ := rd.2 i hi
  exact ⟨mapping,(post.frame.mappings _ (offHeap old post f i hi)).trans found,perm⟩

theorem foreignWritable {c : Mallocng.HeapCall} {o H' p n entry depth request} (old : Mallocng.HeapInv c.E entry c.H)
    (post : Mallocng.HeapPost c o H' depth request) (f : Foreign c.E p n) (wr : Writable c.E.code c.call.mem p n)
    (instructions : ∀ a ∈ c.E.code, Foreign c.E a.1 1) : Writable c.E.code o.store p n := by
  refine ⟨wr.1,?_,?_⟩
  · intro i hi
    obtain ⟨mapping,found,perm⟩ := wr.2.1 i hi
    exact ⟨mapping,(post.frame.mappings _ (offHeap old post f i hi)).trans found,perm⟩
  · intro a codeAt i hi j hj cell src
    have zero : i=0 := by omega
    subst i
    have codeOff := offHeap old post (instructions a codeAt) 0 (by decide)
    simp only [Nat.add_zero] at codeOff
    have dstOff := offHeap old post f j hj
    have loc (x : Nat) (off : Mallocng.OffHeap c.H H' x) :
        Memory.location (Memory.space o.store) x=Memory.location (Memory.space c.call.mem) x := by
      simp only [Memory.location,AddressSpace.resolve,post.frame.mappings x off]
    have addr := toNat_add_ofNat wr.1 hj
    have atCode : (a.1+BitVec.ofNat 64 0)=a.1 := by simp
    rw [atCode,loc _ codeOff] at src
    have codeSrc : Memory.location (Memory.space c.call.mem) (a.1+BitVec.ofNat 64 0).toNat=some cell := by rw [atCode]; exact src
    rw [loc _ (addr ▸ dstOff)]
    exact wr.2.2 a codeAt 0 (by decide) j hj cell codeSrc

/-- An explicitly kept word outside the heap remains readable as well as equal.
This recovers the saved registers and return PC after allocator mappings change. -/
theorem savedWord {c : Mallocng.HeapCall} {o H' p entry depth request} (old : Mallocng.HeapInv c.E entry c.H)
    (post : Mallocng.HeapPost c o H' depth request) (f : Foreign c.E p 8) (rd : Readable c.call.mem p 8)
    (inside : (p,8)∈c.keep) : Readable o.store p 8 ∧ memLoad o.store p 64=memLoad c.call.mem p 64 := by
  refine ⟨foreignReadable old post f rd,?_⟩
  have kept := fieldKept (off:=0) (bits:=64) post.keep inside (by decide)
  simpa [field] using kept

end ProvableZdr.Llama2c.Musl.Stdio.FileHeap
