import ProvableZdr.Llama2c.BuildTokenizer.FileCursor
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng

/-- Changes outside the FILE preserve its unread buffer whenever the
    kernel still places the tokenizer descriptor at the fetched offset. -/
theorem Cursor.ofFileBytes {A E H m k fp tok bytes logical unread}
    (h : Cursor m fp tok bytes logical unread) (rep : FileRep m fp .tokenizer)
    (own : (fp,allocationBytes)∈H.allocs) (inv : HeapInv E m H)
    (payload : BytesKept m k A) (covered : (fp,allocationBytes)∈A) (atFd : At k tok (logical+unread)) :
    Cursor k fp tok bytes logical unread := by
  have first := FileHeap.fieldKept (off:=8) (bits:=64) payload covered (by decide)
  have last := FileHeap.fieldKept (off:=16) (bits:=64) payload covered (by decide)
  refine ⟨atFd,h.limit,h.cap,first ▸ h.low,?_,?_⟩
  · rw [first,last]; exact h.range
  intro i hi
  rw [first]
  apply Eq.trans _ (h.byte i hi)
  have low := (FileHeap.allocationAccess inv own).1.1
  have base : (FileKind.tokenizer.buffer fp).toNat=fp.toNat+240 :=
    toNat_add_ofNat low (by decide : 240<allocationBytes)
  rcases rep.readBounds with ⟨start,stop⟩ | ⟨start,_,stop⟩
  · have size := h.range; rw [start,stop] at size; change 0=0+unread at size; omega
  have count := h.range
  rw [base] at start stop
  change _≤fp.toNat+240+1024 at stop
  let k := (field m fp 8 64).toNat-fp.toNat+i
  have fit : k+8/8≤allocationBytes := by unfold k; change _≤1264; omega
  have at_ : field m fp 8 64+BitVec.ofNat 64 i=fp+BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat h.low hi,toNat_add_ofNat low (by omega : k<allocationBytes)]
    dsimp [k]; omega
  rw [at_]; exact FileHeap.fieldKept payload covered fit

theorem Cursor.ofPayload {E H m k fp tok bytes logical unread}
    (h : Cursor m fp tok bytes logical unread) (rep : FileRep m fp .tokenizer)
    (own : (fp,allocationBytes)∈H.allocs) (inv : HeapInv E m H)
    (payload : BytesKept m k H.allocs) (atFd : At k tok (logical+unread)) :
    Cursor k fp tok bytes logical unread :=
  h.ofFileBytes rep own inv payload own atFd

/-- Piece malloc cannot consume a byte of the next record. Even a short
    buffered read with a nonzero offset retains its unread suffix verbatim. -/
theorem Cursor.afterMalloc {hc : HeapCall} {o H' fp tok bytes logical unread}
    (h : Cursor hc.call.mem fp tok bytes logical unread)
    (rep : FileRep hc.call.mem fp .tokenizer) (own : (fp,allocationBytes)∈hc.H.allocs)
    (inv : HeapInv hc.E hc.call.mem hc.H) (post : HeapPost hc o H')
    (payload : BytesKept hc.call.mem o.store hc.H.allocs) :
    Cursor o.store fp tok bytes logical unread := by
  exact h.ofPayload rep own inv payload (h.kernel.afterHeap post.frame)

end ProvableZdr.Llama2c.BuildTokenizer.File
