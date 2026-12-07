import ProvableZdr.Llama2c.Musl.Stdio.RemainingInput
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86Proofs LinuxUser LinuxUserProofs Composition Mallocng Musl.Stdio

/-- The remaining launch suffix at the tail free. A nonempty FILE window
    lies in a caller keep range. The empty window may have null cursors. -/
def RemainingAtFree (l : Launch) (c : HeapCall) : Prop :=
  ∃ used buffered, BufferedBytes c.call.mem buffered ∧
    buffered ++ Spec.Llama2c.pipeBytes {l.initial with external := c.call.mem} l.ports.source =
      (Spec.Llama2c.stdin l.sys l.user).drop used ∧
    (buffered ≠ [] → FileHeap.Covered c.keep (field c.call.mem stdin 8 64) buffered.length)

private theorem coveredBuffer {m buf keepRanges} (window : BufferedBytes m buf)
    (file : FileRep m stdin .stdin) (keep : (0x4177e0,1032) ∈ keepRanges) (nonempty : buf ≠ []) :
    FileHeap.Covered keepRanges (field m stdin 8 64) buf.length := by
  have len := List.length_pos_iff.mpr nonempty
  have extent : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + buf.length := window.extent
  rcases file.readBounds with ⟨zero,last⟩ | ⟨low,_,high⟩
  · rw [zero,last] at extent
    simp at extent
    omega
  · let pos := field m stdin 8 64
    change 0x4177e8 ≤ pos.toNat at low
    change (field m stdin 16 64).toNat ≤ 0x4177e8+1024 at high
    change (field m stdin 16 64).toNat = pos.toNat + buf.length at extent
    refine ⟨0x4177e0,1032,pos.toNat-0x4177e0,keep,?_,by omega⟩
    have addr : 0x4177e0 + (pos.toNat-0x4177e0) = pos.toNat :=
      Nat.add_sub_of_le (by omega)
    change pos = BitVec.ofNat 64 0x4177e0 + BitVec.ofNat 64 (pos.toNat-0x4177e0)
    rw [←BitVec.ofNat_add,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- The standard stdin allocation covers every unread FILE byte. Null cursors
    can occur only for the empty window and need no allocation coverage. -/
theorem RemainingAtFree.ofWindow {l c} (input : RemainingInput l c.call.mem)
    (file : FileRep c.call.mem stdin .stdin) (keep : (0x4177e0,1032) ∈ c.keep) :
    RemainingAtFree l c := by
  obtain ⟨used,buf,window,suffix⟩ := input
  exact ⟨used,buf,window,suffix,coveredBuffer window file keep⟩

/-- Any native heap call preserving stdin and its unread backing range keeps
    the exact suffix supplied at entry, including malloc's failure return. -/
theorem inputAfterHeap {l c o J scratch request} {s : KernelState} {remaining buffered}
    (window : BufferedBytes c.call.mem buffered)
    (suffix : buffered ++ Spec.Llama2c.pipeBytes {s with external := c.call.mem} l.ports.source = remaining)
    (covered : buffered ≠ [] → FileHeap.Covered c.keep (field c.call.mem stdin 8 64) buffered.length)
    (post : HeapPost c o J scratch request) (file : (stdin,fileBytes) ∈ c.keep) :
    PipeInputWindow l {s with external := o.store} remaining := by
  have pos := FileHeap.fieldKept (off:=8) (bits:=64) post.keep file (by decide)
  have last := FileHeap.fieldKept (off:=16) (bits:=64) post.keep file (by decide)
  have pipe := KernelKept.field_eq (fun m => m.pipe? l.ports.source) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) post.frame.kernel
  refine ⟨buffered,?_,?_⟩
  · refine ⟨by rw [last,pos]; exact window.extent,?_,?_⟩
    · intro ne
      obtain ⟨base,size,off,member,start,fits⟩ := covered ne
      have whole : Readable o.store base size := (post.keepAfter _ member).2
      have len := List.length_pos_iff.mpr ne
      have addr := toNat_add_ofNat whole.1 (show off < size by omega)
      rw [pos,start]
      apply whole.sub <;> omega
    · intro i hi
      obtain ⟨base,size,off,member,start,fits⟩ := covered (by intro h; simp [h] at hi)
      rw [pos,start,BitVec.add_assoc,←BitVec.ofNat_add]
      have kept := FileHeap.fieldKept (off:=off+i) (bits:=8) post.keep member (by omega)
      apply kept.trans
      change memLoad c.call.mem (base + BitVec.ofNat 64 (off+i)) 8 = _
      simpa only [start,BitVec.add_assoc,←BitVec.ofNat_add] using window.bytes i hi
  · simpa only [Spec.Llama2c.pipeBytes,pipe] using suffix

theorem RemainingAtFree.afterFree {l c o J} (input : RemainingAtFree l c)
    (post : HeapPost c o J freeScratch none) (file : (stdin,fileBytes) ∈ c.keep) :
    RemainingInput l o.store := by
  obtain ⟨used,buffered,window,suffix,covered⟩ := input
  exact ⟨used,inputAfterHeap window suffix covered post file⟩

/-- Lift a pipe window across a heap call using the measured stdin buffer
    range, without assuming the FILE cursors coincide. -/
theorem windowAfterHeap {l c o J scratch request} {s : KernelState} {remaining}
    (input : PipeInputWindow l {s with external := c.call.mem} remaining)
    (stdinFile : FileRep c.call.mem stdin .stdin) (buffer : (0x4177e0,1032) ∈ c.keep)
    (post : HeapPost c o J scratch request) (file : (stdin,fileBytes) ∈ c.keep) :
    PipeInputWindow l {s with external := o.store} remaining := by
  obtain ⟨bytes,window,suffix⟩ := input
  exact inputAfterHeap window suffix (coveredBuffer window stdinFile buffer) post file

end ProvableZdr.Llama2c.ChatLoop.Public
