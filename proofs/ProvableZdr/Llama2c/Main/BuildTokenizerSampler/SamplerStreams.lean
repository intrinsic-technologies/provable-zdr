import ProvableZdr.Llama2c.Launch.HeapImage
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerPost
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Musl.Stdio Mallocng

/-- The three static FILEs and their headers survive the sampler allocation even
when brk or mmap changes the address space. The old heap FILE list is empty. -/
theorem samplerStreamsAfter {l H s z o J} (slot : SamplerSlot l H s)
    (old : Concrete.StdioInv l s H) (hp : HeapPost (heapCallAt l H s) o J)
    (stored : o.store=z.external) (pipe : PipeFrame l z)
    (clean : Pristine l z) : Concrete.StdioInv l z J := by
  let base := reg s .rsp+8
  have loc := slot.1.toMainLocalsMem
  have floor : 0x416fe0 ≤ (scratchBase (heapCallAt l H s) stackScratch).toNat := by
    have eq : scratchBase (heapCallAt l H s) stackScratch = (base+968)-2000 := by
      unfold scratchBase
      rw [heapCallAt_rsp]
      dsimp only [base,stackScratch]
      bv_omega
    have pos := loc.heap.window.at_ (k:=2000) (by decide)
    change ((base+968)-2000).toNat = (base+968).toNat-2000 at pos
    have lo := loc.layout.stackBase
    change 0x419000 ≤ (base+968).toNat-32712 at lo
    rw [eq,pos]
    omega
  have image := imageAfterHeap loc.heap.inv hp floor old.rodata old.gotFdopen
  have keep : BytesKept s.external z.external (samplerKeep s.external base) := stored ▸ hp.keep
  have holds {r : Range} (h : r∈FileHeap.staticRanges) : r∈samplerKeep s.external base := by
    simp only [samplerKeep,List.mem_append]; exact .inr h
  have foreign {p : Ptr} {n : Nat} (lo : 0x416fa0≤p.toNat) (hi : p.toNat+n≤0x416fa0+0x1220) :
      FileHeap.Foreign (heapEnv l) p n := ⟨_,loc.layout.dataSeg,lo,hi⟩
  have rd {p : Ptr} {n : Nat} (lo : 0x416fa0≤p.toNat) (hi : p.toNat+n≤0x416fa0+0x1220)
      (h : Readable s.external p n) : Readable z.external p n :=
    stored ▸ FileHeap.foreignReadable loc.heap.inv hp (foreign lo hi) h
  have wr {p : Ptr} {n : Nat} (lo : 0x416fa0≤p.toNat) (hi : p.toNat+n≤0x416fa0+0x1220)
      (h : Writable Img.code s.external p n) : Writable Img.code z.external p n :=
    stored ▸ FileHeap.foreignWritable loc.heap.inv hp (foreign lo hi) h loc.layout.instructions
  have rep {p kind} (entry : FileRep s.external p kind) (hp0 : 0x416fa0≤p.toNat)
      (hp1 : p.toNat+Musl.Stdio.fileBytes≤0x4181c0) (hb0 : 0x416fa0≤(kind.buffer p).toNat)
      (hb1 : (kind.buffer p).toNat+kind.capacity≤0x4181c0) (kept : (p,Musl.Stdio.fileBytes)∈FileHeap.staticRanges) :
      FileRep z.external p kind := by
    apply entry.words (rd hp0 hp1 entry.readable) (wr hp0 hp1 entry.writable)
      (rd hb0 hb1 entry.bufRead) (wr hb0 hb1 entry.bufWrite)
    intro off bits listed
    exact FileHeap.fieldKept keep (holds kept) (repWordsFit _ listed).2
  have cell {p bits} (w : (p,bits)∈Refill.globalWords) :
      memLoad z.external p bits=memLoad s.external p bits := by
    obtain ⟨b,n,k,h,rfl,fit⟩ := FileHeap.staticWordsCovered w
    exact FileHeap.fieldKept keep (holds h) fit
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
    (by unfold CutCharge; rw [clean.output]; exact Nat.zero_le _),head,stored ▸ image.1,stored ▸ image.2⟩
  · intro pair mem
    obtain ⟨lo,hi,listed⟩ := atRefs pair mem
    obtain ⟨read,eq⟩ := old.references pair mem
    exact ⟨rd lo hi read,(cell listed).trans eq⟩
  · intro eof
    have flags := FileHeap.fieldKept keep (holds (by decide : (stdin,Musl.Stdio.fileBytes)∈FileHeap.staticRanges))
      (by decide : 0+32/8≤Musl.Stdio.fileBytes)
    rw [flags] at eof
    have empty := (old.eof eof).1
    have src : Llama2c.pipeBytes z l.ports.source=Llama2c.pipeBytes s l.ports.source := by
      unfold Llama2c.pipeBytes KernelData.pipe?; rw [←stored,hp.frame.kernel.pipes]; rfl
    exact ⟨src.trans empty,clean.empty⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
