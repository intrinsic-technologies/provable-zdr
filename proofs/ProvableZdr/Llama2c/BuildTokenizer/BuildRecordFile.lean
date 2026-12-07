import ProvableZdr.Llama2c.BuildTokenizer.BuildCloseRecords
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainFiles
import ProvableZdr.Llama2c.BuildTokenizer.FileCursorHeap
import ProvableZdr.Llama2c.ReadCheckpoint.RefillKernel

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout SingleSpaceId UnmappedFile FileImage RefillKernel)

/-- Kernel and FILE observations needed throughout the record loop. The
    logical offset precedes the unread suffix already fetched from fd 4. -/
structure RecordFile (e : OpenEnv) (pages : ReadFileVector.Pages) (H : HeapState) (m : KernelData)
    (fp : Ptr) (pos left : Nat) : Prop where
  streams : StdioInv e.streams (FileHeap.owns H) [⟨fp,.tokenizer⟩] e.phase m
  cursor : File.Cursor m fp e.streams.tok Spec.Llama2c.tokBytes.toList pos left
  image : FileImage m e.streams.tok pages Spec.Llama2c.tokBytes.toList
  tree : m.fileSystem=e.initial.external.fileSystem
  single : SingleSpaceId m
  fresh : UnmappedFile (Memory.space m) e.streams.tok
  zero : (Memory.space m).mappingAt? 0=none
  current : m.current=some e.tid
  timer : NoArmedTimer m
  process : FaultProcess m e.tid

theorem RecordFile.refill {e pages H m fp pos left} (h : RecordFile e pages H m fp pos left)
    (sys : HeapSys m) : RefillKernel m e.streams.tok pages Spec.Llama2c.tokBytes.toList e.initial :=
  ⟨sys,h.single.onlyCurrent,h.tree,h.image⟩

theorem RecordFile.afterStack {e pages H m k fp pos left tp R below above W}
    (h : RecordFile e pages H m fp pos left) (layout : StdioLayout e.env tp R below above)
    (heap : HeapInv e.env m H) (sys : HeapSys m) (win : Window m R below above)
    (fr : KeptBytes m k W) (local_ : ∀ x∈W, InWindow R below 0 x) :
    RecordFile e pages H k fp pos left := by
  have inside (x : Range) (hx : x∈W) : InWindow R below above x := by
    obtain ⟨j,lo,fit,addr⟩ := local_ x hx; exact ⟨j,lo,by omega,addr⟩
  have payload := mainAllocationsStack layout heap win fr inside
  obtain ⟨_,own,rep,_⟩ := h.streams.heapFiles ⟨fp,.tokenizer⟩ List.mem_cons_self
  obtain ⟨_,eq⟩ := fr.eq
  have writes (x : Range) (hx : x∈W) : Writable Img.code m x.1 x.2 := by
    obtain ⟨j,low,fit,addr⟩ := local_ x hx; rw [addr]; exact win.writeAt low (by omega)
  exact ⟨h.streams.afterStack fr (mainStreamsStack layout heap win h.streams inside),
    h.cursor.ofPayload rep own heap payload (h.cursor.kernel.kept fr),h.image.kept fr sys.files writes,
    eq ▸ h.tree,h.single.kept fr,fr.space ▸ h.fresh,fr.space ▸ h.zero,eq ▸ h.current,eq ▸ h.timer,h.process.kept fr⟩

theorem RecordFile.afterMalloc {hc : HeapCall} {e pages H' o fp pos left R below above}
    (h : RecordFile e pages hc.H hc.call.mem fp pos left)
    (layout : StdioLayout hc.E hc.tp R below above) (inv : HeapInv hc.E hc.call.mem hc.H)
    (post : HeapPost hc o H') (payload : BytesKept hc.call.mem o.store hc.H.allocs)
    (live : ∀ x∈hc.H.allocs,x∈H'.allocs) (fixed : ∀ x∈FileHeap.staticRanges,x∈hc.keep) :
    RecordFile e pages H' o.store fp pos left := by
  obtain ⟨_,own,rep,_⟩ := h.streams.heapFiles ⟨fp,.tokenizer⟩ List.mem_cons_self
  exact ⟨mainStreamsAfterMalloc layout inv post payload live fixed h.streams,
    h.cursor.afterMalloc rep own inv post payload,h.image.afterHeap post,post.frame.files.1.trans h.tree,
    h.single.afterHeap post,post.fileFresh h.fresh,
    (post.mappingAt_pageZero inv.1 (by decide : 0<BackingStore.pageSize)).trans h.zero,
    post.frame.kernel.current.trans h.current,Fdopen.quietAfterHeap post h.timer,h.process.afterHeap h.current post.frame.kernel⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
