import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteState
import ProvableZdr.Llama2c.Musl.Fmt.Print.FittingBytes

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

theorem spanLength (m : KernelData) (p : BitVec 64) (n : Nat) : (chunk m p n).length=n := List.length_ofFn

private theorem copiedChunk {m k src dst n} (same : ∀ i<n,
    memByte k (dst+u64 i)=memByte m (src+u64 i)) : chunk k dst n=chunk m src n := by
  unfold chunk WriteRequest.chunk
  congr 1; funext i
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  simpa [memLoad] using same i.val i.isLt

/-- The prefix already committed to the string and the newly copied span
are adjacent slices of the same injective destination. This includes an
empty old prefix and sources that overlap one another. -/
theorem SnState.appendBytes {c S co b d q space m k t src len old}
    (h : SnInput c S co b d q space) (st : SnState c S co d q space old m)
    (source : (src,len)∈snSources c b q) (fit : old.length+len≤q+snCount c)
    (copied : KeptBytes m k [(S,8),(d+u64 old.length,len)])
    (same : ∀ i<len, memByte k (d+u64 old.length+u64 i)=memByte m (src+u64 i))
    (cookie : KeptBytes k t [(co,16)]) :
    chunk t d (old.length+len)=old++chunk c.mem src len := by
  have cap : old.length+len<snCapacity c q := by unfold snCapacity; omega
  have addr : (d+u64 old.length).toNat=d.toNat+old.length := toNat_add_ofNat h.output.low (by omega : old.length<snCapacity c q)
  have low := h.output.low
  have disjoint : Apart c.mem d old.length (d+u64 old.length) len := by
    apply h.output.injective.apart (by omega) (by omega)
    · intro i hi; constructor <;> omega
    · intro j hj; constructor <;> omega
    · exact .inl (by omega)
  have prefix_ : chunk k d old.length=old := by
    apply Eq.trans (chunkKept copied (by omega) ?_) st.data
    intro w hw
    apply Apart.of_space' st.frame.space
    rcases List.mem_cons.mp hw with rfl|one
    · have away := (h.stackDst.sub low (Nat.le_refl _) (by change d.toNat+old.length≤d.toNat+snCapacity c q; omega)).symm
      exact away.sub h.stack.low (Nat.le_refl _) (by change S.toNat+8≤S.toNat+56; omega)
    · obtain rfl := List.mem_singleton.mp one; exact disjoint
  have first : chunk m src len=chunk c.mem src len :=
    chunkKept st.frame (h.text _ source).1 (h.sourceAway _ source)
  have full : chunk t d (old.length+len)=chunk k d (old.length+len) := by
    apply chunkKept cookie (by omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    apply Apart.of_space' (st.frame.trans copied).space
    exact (h.cookieDst.sub low (Nat.le_refl _) (by omega)).symm
  rw [full,chunkAppend,prefix_,copiedChunk same,first]

/-- Commit one of sn_write's two actual spans, including both cookie
stores. The pointer and space arithmetic use the rendered-length bound. -/
theorem SnState.afterSpan {c S co b d q space m k src len old} (which : SnSpan)
    (h : SnInput c S co b d q space) (st : SnState c S co d q space old m)
    (source : (src,len)∈snSources c b q) (fit : old.length+len≤q+snCount c)
    (copied : KeptBytes m k [(S,8),(d+u64 old.length,len)])
    (same : ∀ i<len, memByte k (d+u64 old.length+u64 i)=memByte m (src+u64 i)) :
    SnState c S co d q space (old++chunk c.mem src len)
      (snAdvance which k co (d+u64 old.length+u64 len) (u64 (space-old.length)-u64 len)) := by
  have area := h.area.ofSpace (st.frame.trans copied).space
  have amt : u64 (space-old.length)-u64 len=u64 (space-(old.length+len)) := by
    have le := h.fits
    have lt := h.limit
    change BitVec.ofNat 64 (space-old.length)-BitVec.ofNat 64 len=_
    rw [BitVec.ofNat_sub_ofNat_of_le _ len (by omega) (by omega)]
    congr 1; omega
  obtain ⟨delta,ptr,remaining⟩ := snAdvanceFields which area (d+u64 old.length+u64 len) (u64 (space-old.length)-u64 len)
  have foot := h.copyFootprint old.length fit copied delta
  refine ⟨h.accumulate st.frame foot,st.saved.afterCopies h st.frame.space foot,?_,?_,?_,?_⟩
  · simpa [spanLength] using fit
  · rw [List.length_append,spanLength,ptr]; simp only [u64,BitVec.ofNat_add,BitVec.add_assoc]
  · simpa only [List.length_append,spanLength,amt] using remaining
  · rw [List.length_append,spanLength]; exact st.appendBytes h source fit copied same delta

end ProvableZdr.Llama2c.Musl.Fmt.Print
