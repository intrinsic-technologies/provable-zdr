import ProvableZdr.Llama2c.Musl.Stdio.OpenKernel
import ProvableZdr.Llama2c.Musl.Stdio.FileAccess
import ProvableZdr.Mallocng.View

namespace ProvableZdr.Llama2c.Musl.Stdio.FileHeap
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem allocationAligned {E m H} (inv : Mallocng.HeapInv E m H) {p n} (owned : owns H m p n) :
    p.toNat%16=0 := by
  obtain ⟨s,live,eq⟩ := List.mem_filterMap.mp owned
  cases occ : s.occ with
  | group addr => rw [occ] at eq; contradiction
  | user size =>
    rw [occ] at eq
    cases eq
    obtain ⟨_,_,_,view⟩ := inv.slotView live
    exact view.aligned

/-- The two pieces of a successful __fdopen allocation used by the binary:
the aligned 232-byte FILE and the 1024-byte data area following eight unget bytes. -/
structure Storage (k : KernelData) (p : Ptr) : Prop where
  nonnull : p≠0
  aligned : p.toNat%16=0
  header : FileAccess k p
  bufferRead : Readable k (p+240) 1024
  bufferWrite : Writable code k (p+240) 1024
  separate : Apart k p 232 (p+240) 1024

private theorem storage {k p} (ne : p≠0) (align : p.toNat%16=0) (inj : AllInjective k)
    (rd : Readable k p allocationBytes) (wr : Writable code k p allocationBytes) : Storage k p := by
  have addr : (p+240).toNat=p.toNat+240 := toNat_add_ofNat rd.1 (by decide : 240<allocationBytes)
  have low := rd.1
  change p.toNat+1264≤Memory.userLimit at low
  have hdr : Readable k p 232 := rd.sub (Nat.le_refl _) (by change p.toNat+232≤p.toNat+1264; omega)
  have data : Readable k (p+240) 1024 := rd.sub (by rw [addr]; omega) (by rw [addr]; change p.toNat+240+1024≤p.toNat+1264; omega)
  refine ⟨ne,align,⟨hdr,wr.sub (Nat.le_refl _) (by change p.toNat+232≤p.toNat+1264; omega),?_⟩,data,?_,?_⟩
  · intro a b ha hb; exact inj a b trivial trivial
  · exact wr.sub (by rw [addr]; omega) (by rw [addr]; change p.toNat+240+1024≤p.toNat+1264; omega)
  · exact inj.apart hdr.1 data.1 (Or.inl (by change p.toNat+232≤(p+240).toNat; rw [addr]; omega))

theorem Storage.ofNewAlloc {c : Mallocng.HeapCall} {o J depth}
    (heap : Mallocng.HeapPost c o J depth) (codeEq : c.E.code = code)
    (fresh : Mallocng.NewAlloc c.E o.store c.H J (word o.values 0) allocationBytes) :
    Storage o.store (word o.values 0) ∧ owns J o.store (word o.values 0) allocationBytes := by
  obtain ⟨ne,allocs,rd,wr⟩ := fresh
  have own : owns J o.store (word o.values 0) allocationBytes := by
    unfold owns; rw [allocs]; exact List.mem_cons_self ..
  exact ⟨storage ne (allocationAligned heap.inv own) heap.inj rd (codeEq ▸ wr),own⟩

/-- Consume the public allocator's post while retaining the descriptor opened
immediately beforehand, including on failure and after any timer expiries. -/
theorem fdopenMalloc {tid} {c : Mallocng.HeapCall} {fd file o rs}
    (old : DescriptorIs c.call.mem fd (.file file)) (codeEq : c.E.code=code)
    (size : word c.call.args 7=BitVec.ofNat 64 allocationBytes) (post : (Mallocng.mallocSpec (rule tid)).post c o rs) :
    (∀ r ∈ rs, rule tid r) ∧ ∃ H', Mallocng.HeapPost c o H' ∧ DescriptorIs o.store fd (.file file) ∧
      Mallocng.BytesKept c.call.mem o.store c.H.allocs ∧
      let p := word o.values 0
      (p=0 ∧ H'.allocs=c.H.allocs) ∨
        (Storage o.store p ∧ owns H' o.store p allocationBytes ∧ H'.allocs=(p,allocationBytes)::c.H.allocs) := by
  obtain ⟨calls,H',heap,kept,reply⟩ := malloc_result size post
  refine ⟨calls,H',heap,OpenLookup.allocatedAcrossHeap heap.frame old,kept,?_⟩
  rcases reply with fail | ⟨ne,own,rd,wr,live⟩
  · exact .inl fail
  · exact .inr ⟨storage ne (allocationAligned heap.inv own) heap.inj rd (codeEq ▸ wr),own,live⟩

end ProvableZdr.Llama2c.Musl.Stdio.FileHeap
