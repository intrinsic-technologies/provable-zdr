import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Musl.Stdio Mallocng

/-- Stack writes leave the FILE list's two physical links in their live allocations. -/
private theorem keptLinks {m k : KernelData} {fs : List OpenFileSlot} {prev head : Ptr}
    (links : Linked m prev head fs)
    (fields : ∀ f ∈ fs, ∀ off bits, off+bits/8≤Musl.Stdio.fileBytes →
      field k f.ptr off bits = field m f.ptr off bits) : Linked k prev head fs := by
  induction fs generalizing prev head with
  | nil => exact links
  | cons f rest ih =>
    obtain ⟨first,back,tail⟩ := links
    refine ⟨first,(fields f List.mem_cons_self 104 64 (by decide)).trans back,?_⟩
    rw [fields f List.mem_cons_self 112 64 (by decide)]
    exact ih tail (fun x h => fields x (List.mem_cons_of_mem _ h))

/-- All static and heap-backed FILEs retain their fields across a write
inside main's foreign stack range. This applies to either stdin buffer state. -/
theorem stdioAfterStackWrite {l H s z} (files : Concrete.StdioInv l s H)
    (store : z.external = {s.external with backing := z.external.backing})
    (staticWords : ∀ (p : Ptr) bits, p.toNat+bits/8≤0x419000 → memLoad z.external p bits = memLoad s.external p bits)
    (liveWords : ∀ (p : Ptr) n, (p,n)∈H.allocs → ∀ off bits, off+bits/8≤n →
      field z.external p off bits = field s.external p off bits) : Concrete.StdioInv l z H := by
  have view : Memory.space z.external = Memory.space s.external := by rw [store]; rfl
  have read {a n} (h : Readable s.external a n) : Readable z.external a n := by rw [store]; exact h
  have write {a n} (h : Writable Img.code s.external a n) : Writable Img.code z.external a n := by rw [store]; exact h
  have file {a : Ptr} {kind} (rep : FileRep s.external a kind) (low : a.toNat+Musl.Stdio.fileBytes≤0x419000) :
      FileRep z.external a kind := by
    apply rep.ofFields view
    intro off bits within
    apply staticWords
    have small : off < 2^64 := by omega
    have addr : a.toNat+off < 2^64 := by omega
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt addr]
    omega
  have src : Llama2c.pipeBytes z l.ports.source = Llama2c.pipeBytes s l.ports.source := by
    unfold Llama2c.pipeBytes; rw [store]; rfl
  refine ⟨file files.staticIn (by decide),file files.staticOut (by decide),file files.staticErr (by decide),
    ?_,⟨read files.threads.1,(staticWords _ _ (by decide)).trans files.threads.2⟩,
    ⟨read files.locks.1,(staticWords _ _ (by decide)).trans files.locks.2⟩,
    ⟨read files.listLock.1,(staticWords _ _ (by decide)).trans files.listLock.2⟩,
    ⟨read files.listHead.1,write files.listHead.2⟩,?_,?_,?_,BuildTokenizerSampler.pipeFrameBacking files.endpoints store,
    BuildTokenizerSampler.cutChargeBacking files.budget store ?_, (staticWords 0x4177c0 64 (by decide)).trans files.noFiles,
    (files.imageOfStaticWords view staticWords).1,(files.imageOfStaticWords view staticWords).2⟩
  · intro pair member
    obtain ⟨rd,value⟩ := files.references pair member
    exact ⟨read rd,(staticWords _ _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans value⟩
  · obtain ⟨fs,linked,ptrs,kinds,count,owned,pairs,statics⟩ := files.files
    have kept (f) (h : f∈fs) (off bits : Nat) (bound : off+bits/8≤Musl.Stdio.fileBytes) :
        field z.external f.ptr off bits = field s.external f.ptr off bits :=
      liveWords f.ptr allocationBytes (owned f h).2.1 off bits (Nat.le_trans bound (by decide))
    refine ⟨fs,?_,ptrs,kinds,count,?_,?_,?_⟩
    · rw [staticWords 0x4177c0 64 (by decide)]
      exact keptLinks linked kept
    · intro f h
      obtain ⟨kind,alloc,physical,fd⟩ := owned f h
      exact ⟨kind,alloc,physical.ofFields view (kept f h),by rw [store]; exact fd⟩
    · intro f hf g hg diff
      exact Apart.of_space' view (pairs f hf g hg diff)
    · intro f hf a ha
      exact Apart.of_space' view (statics f hf a ha)
  · rw [src]; exact files.input
  · intro eof
    have h : field s.external stdin 0 32 &&& 16 ≠ 0 := by
      change memLoad z.external (stdin+0) 32 &&& 16 ≠ 0 at eof
      rwa [staticWords _ _ (by decide)] at eof
    obtain ⟨empty,cursor⟩ := files.eof h
    exact ⟨src.trans empty,(staticWords (stdin+8) 64 (by decide)).trans
      (cursor.trans (staticWords (stdin+16) 64 (by decide)).symm)⟩
  · intro f hf off ho
    apply staticWords
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ho
    rcases hf with rfl|rfl <;> rcases ho with rfl|rfl <;> decide

end ProvableZdr.Llama2c.Main.Cleanup
