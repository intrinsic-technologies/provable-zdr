import ProvableZdr.Llama2c.Calls.FdopenReady
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange

/-!
# The caller's window and kept words after an allocator call

After a `HeapPost` from memory `M`:
- the window is still a window (`windowAfter`): its bytes are foreign to the heap, so the
  allocator keeps their mappings (`FileHeap.foreignReadable`/`foreignWritable`), and the store is
  `AllInjective`;
- a new allocation is apart from every foreign piece (`allocApartAfter`);
- every kept range loads as in `M` (`keptLoad`), and every range inside a kept one (`coveredLoad`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Mallocng

variable {hc : HeapCall} {o : CFG.Output Value KernelData Reg.count} {H' : HeapState}

theorem windowAfter (post : HeapPost hc o H') (old : HeapInv hc.E hc.call.mem hc.H) (codeEq : hc.E.code = code)
    (instructions : ∀ x ∈ hc.E.code, FileHeap.Foreign hc.E x.1 1) {rsp : BitVec 64} {below above : Nat}
    (w : Window hc.call.mem rsp below above) (f : FileHeap.Foreign hc.E (rsp - BitVec.ofNat 64 below) (below + above)) :
    Window o.store rsp below above := by
  have fw : FileHeap.Foreign hc.E (rsp - BitVec.ofNat 64 below) below := by
    obtain ⟨x, hx, lo, hi⟩ := f; exact ⟨x, hx, lo, by omega⟩
  have wr := w.write
  rw [← codeEq] at wr
  have wr' := FileHeap.foreignWritable old post fw wr instructions
  rw [codeEq] at wr'
  exact ⟨w.low, w.high, FileHeap.foreignReadable old post f w.read, wr', post.inj⟩

theorem allocApartAfter (post : HeapPost hc o H') {p : BitVec 64} {n : Nat} (own : (p, n) ∈ H'.allocs)
    {k : Nat} (hk : k ≤ n) {b : BitVec 64} {len : Nat} (hb : b.toNat + len ≤ Memory.userLimit)
    (f : FileHeap.Foreign hc.E b len) : Apart o.store p k b len := by
  have rd := (FileHeap.allocationAccess post.inv own).1
  have d := alloc_foreign post.inv own f
  refine post.inj.apart (by have := rd.1; omega) hb ?_
  unfold NumDisjoint at d ⊢; dsimp only at d ⊢; omega

theorem keptLoad (post : HeapPost hc o H') {x : BitVec 64} {len : Nat} (hx : (x, len) ∈ hc.keep) {n : Nat}
    (hn : n / 8 ≤ len) : memLoad o.store x n = memLoad hc.call.mem x n := by
  have e := FileHeap.fieldKept (off := 0) (bits := n) post.keep hx (by omega)
  simpa [Musl.Stdio.field] using e

theorem coveredLoad (post : HeapPost hc o H') {x : BitVec 64} {len : Nat} (hx : FileHeap.Covered hc.keep x len)
    {n : Nat} (hn : n / 8 ≤ len) : memLoad o.store x n = memLoad hc.call.mem x n := by
  obtain ⟨base, size, off, mem, rfl, fit⟩ := hx
  exact FileHeap.fieldKept post.keep mem (by omega)

end ProvableZdr.Llama2c.Calls
