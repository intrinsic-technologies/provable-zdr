import ProvableZdr.Llama2c.MapWeights.EndpointFiles
import ProvableZdr.Llama2c.MapWeights.ClassifierSite
import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Musl.Stdio Mallocng Llama2c.Main.BuildTokenizerSampler

/-- Rebuild the empty static FILE list after the mapper, using the native
    permissions and byte frames and the pipe endpoint frame of the walk. -/
theorem FinalAt.stdio {p g C o J l ds H z} (fa : FinalAt p g C o J) (cut : CutState l .weights ds H)
    (entry : p.outer.mem=(atPrefix l ds).external) (stored : o.store=z.external) (env : p.env=heapEnv l)
    (statics : ∀ k ∈ FileHeap.staticRanges, k ∈ keep p)
    (ro : ((0x413000 : BitVec 64),0x2de8) ∈ keep p) (got : ((0x416fd8 : BitVec 64),8) ∈ keep p)
    (pipe : PipeFrame l z) (clean : Pristine l z) : Concrete.StdioInv l z J := by
  let s := atPrefix l ds
  have old : Concrete.StdioInv l s H := cut.files
  have loc : WeightsSlot l ds H s := cut.extra.2.2
  have keep := fa.live.frame
  have perms := fa.live.perms
  rw [entry,stored] at keep
  rw [entry,stored,env] at perms
  have holds := statics
  have foreign {p : Ptr} {n : Nat} (lo : 0x416fa0≤p.toNat) (hi : p.toNat+n≤0x416fa0+0x1220) :
      FileHeap.Foreign (heapEnv l) p n := ⟨_,loc.layout.dataSeg,lo,hi⟩
  have rd {p : Ptr} {n : Nat} (lo : 0x416fa0≤p.toNat) (hi : p.toNat+n≤0x416fa0+0x1220)
      (h : Readable s.external p n) : Readable z.external p n :=
    perms.readable (foreign lo hi) h
  have wr {p : Ptr} {n : Nat} (lo : 0x416fa0≤p.toNat) (hi : p.toNat+n≤0x416fa0+0x1220)
      (h : Writable Img.code s.external p n) : Writable Img.code z.external p n :=
    loc.layout.codeEq ▸ perms.writable (foreign lo hi) (loc.layout.codeEq ▸ h)
  have rep {p kind} (entry : FileRep s.external p kind) (hp0 : 0x416fa0≤p.toNat)
      (hp1 : p.toNat+Musl.Stdio.fileBytes≤0x4181c0) (hb0 : 0x416fa0≤(kind.buffer p).toNat)
      (hb1 : (kind.buffer p).toNat+kind.capacity≤0x4181c0) (kept : (p,Musl.Stdio.fileBytes)∈FileHeap.staticRanges) :
      FileRep z.external p kind := by
    apply entry.words (rd hp0 hp1 entry.readable) (wr hp0 hp1 entry.writable)
      (rd hb0 hb1 entry.bufRead) (wr hb0 hb1 entry.bufWrite)
    intro off bits listed
    exact FileHeap.fieldKept keep (holds _ kept) (repWordsFit _ listed).2
  have cell {p bits} (w : (p,bits)∈Refill.globalWords) :
      memLoad z.external p bits=memLoad s.external p bits := by
    obtain ⟨b,n,k,h,rfl,fit⟩ := FileHeap.staticWordsCovered w
    exact FileHeap.fieldKept keep (holds _ h) fit
  have atRefs (pair : BitVec 64 × BitVec 64) (mem : pair∈([(0x416fc8, stdin),(0x417108, stdin),
      (0x416fd0, stdout),(0x417208, stdout),(0x416fc0, stderr),(0x417008, stderr)] : List _)) :
      0x416fa0≤pair.1.toNat ∧ pair.1.toNat+8≤0x4181c0 ∧ (pair.1,64)∈Refill.globalWords := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have head := (cell (p:=0x4177c0) (bits:=64) (by decide)).trans old.noFiles
  refine ⟨rep old.staticIn (by decide) (by decide) (by decide) (by decide) (by decide),
    rep old.staticOut (by decide) (by decide) (by decide) (by decide) (by decide),
    rep old.staticErr (by decide) (by decide) (by decide) (by decide) (by decide),?_,
    ⟨rd (by decide) (by decide) old.threads.1,(cell (by decide)).trans old.threads.2⟩,
    ⟨rd (by decide) (by decide) old.locks.1,(cell (by decide)).trans old.locks.2⟩,
    ⟨rd (by decide) (by decide) old.listLock.1,(cell (by decide)).trans old.listLock.2⟩,
    ⟨rd (by decide) (by decide) old.listHead.1,wr (by decide) (by decide) old.listHead.2⟩,
    ⟨[],head,by simp⟩,⟨0,Nat.zero_le _,by simpa using clean.source⟩,?_,pipe,
    (by unfold CutCharge; rw [clean.output]; exact Nat.zero_le _),head,?_,?_⟩
  · intro pair mem
    obtain ⟨lo,hi,listed⟩ := atRefs pair mem
    obtain ⟨read,eq⟩ := old.references pair mem
    exact ⟨rd lo hi read,(cell listed).trans eq⟩
  · intro eof
    have flags := FileHeap.fieldKept keep (holds _ (by decide : (stdin,Musl.Stdio.fileBytes)∈FileHeap.staticRanges))
      (by decide : 0+32/8≤Musl.Stdio.fileBytes)
    rw [flags] at eof
    have empty := (old.eof eof).1
    have src : Llama2c.pipeBytes z l.ports.source=Llama2c.pipeBytes s l.ports.source := by
      unfold Llama2c.pipeBytes KernelData.pipe?; rw [perms.pipes]
    exact ⟨src.trans empty,clean.empty⟩
  · refine ⟨?_,?_,stored ▸ fa.live.heap.window.injective⟩
    · intro a n lo hi
      have rd := fa.live.heap.keepMapped _ (List.mem_append_left _ ro)
      exact (stored ▸ rd).sub lo (by change a.toNat+n ≤ 0x413000+0x2de8; exact hi)
    · intro a lo hi
      have offset : a = (0x413000 : BitVec 64)+BitVec.ofNat 64 (a.toNat-0x413000) := by bv_omega
      have eq := keep _ ro (a.toNat-0x413000) (by change a.toNat-0x413000 < 0x2de8; omega)
      rw [←offset] at eq
      exact eq.trans (old.rodata.byte a lo hi)
  · have eq := FileHeap.fieldKept keep got (by decide : 0+64/8≤8)
    simpa [field] using eq.trans (by simpa [field] using old.gotFdopen)

end ProvableZdr.Llama2c.MapWeights
