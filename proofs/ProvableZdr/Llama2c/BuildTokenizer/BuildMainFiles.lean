import ProvableZdr.Llama2c.BuildTokenizer.FaultProcessIO
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainPath
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainStreams
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedSpace
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout OpenLiterals openStaticKeep SingleSpaceId FileImage UnmappedFile readMode)
set_option maxRecDepth 4000

/-- Byte observations and kernel resources supplied at main's tokenizer
    site. The raw checkpoint descriptor is still open; fd 4 is available. -/
structure MainFiles (e : OpenEnv) (pages : ReadFileVector.Pages) (H : HeapState) (ptr : Ptr) (m : KernelData) : Prop where
  ro : RodataAtLaunch m
  literals : OpenLiterals m
  streams : StdioInv e.streams (FileHeap.owns H) [] e.phase m
  resource : Nonempty (OpenEntry.KernelRoom m ptr true)
  read : Readable m ptr 8
  current : m.current=some e.tid
  timer : NoArmedTimer m
  fs : m.fileSystem=e.initial.external.fileSystem
  image : FileImage m e.streams.tok pages Spec.Llama2c.tokBytes.toList
  single : SingleSpaceId m
  fresh : UnmappedFile (Memory.space m) e.streams.tok
  zero : (Memory.space m).mappingAt? 0=none
  process : FaultProcess m e.tid

private theorem roHeap {hc : HeapCall} {o H' R below above}
    (layout : StdioLayout hc.E hc.tp R below above) (inv : HeapInv hc.E hc.call.mem hc.H)
    (old : RodataAtLaunch hc.call.mem) (post : HeapPost hc o H')
    (keep : ((0x413000 : Ptr),0x2de8)∈hc.keep) : RodataAtLaunch o.store := by
  refine ⟨fun a n lo hi => FileHeap.foreignReadable inv post ⟨(0x413000,0x2de8),layout.rodata,lo,hi⟩
    (old.access a n lo hi),?_,post.inj⟩
  intro a lo hi
  have pos : a=(0x413000:Ptr)+BitVec.ofNat 64 (a.toNat-0x413000) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (n:=0x2de8) (by decide) (by omega)]
    change a.toNat=0x413000+(a.toNat-0x413000); omega
  have unchanged := post.keep (0x413000,0x2de8) keep (a.toNat-0x413000) (by change _<0x2de8; omega)
  rw [←pos] at unchanged
  exact unchanged.trans (old.byte a lo hi)

private theorem literalsHeap {hc : HeapCall} {o H'} (old : OpenLiterals hc.call.mem) (post : HeapPost hc o H')
    (static : ∀ x∈openStaticKeep, x∈hc.keep) : OpenLiterals o.store := by
  have tab : (ModeSearch.allowed,8)∈hc.keep := static _ (by decide)
  have mode : (readMode,10)∈hc.keep := static _ (by decide)
  have reader : (Fdopen.readPtr,8)∈hc.keep := static _ (by decide)
  refine ⟨⟨(post.keepAfter _ tab).2,(keptLoad post tab (by decide : 8/8≤8)).trans old.mode.tableHead,
    (post.keepAfter _ mode).2,(keptLoad post mode (by decide : 8/8≤10)).trans old.mode.readMode,
    (FileHeap.fieldKept (off:=1) (bits:=8) post.keep mode (by decide)).trans old.mode.binary,
    (FileHeap.fieldKept (off:=2) (bits:=8) post.keep mode (by decide)).trans old.mode.nul⟩,
    (keptLoad post reader (by decide : 64/8≤8)).trans old.reader⟩

theorem MainFiles.afterMalloc {hc : HeapCall} {e pages ptr o H' R below above}
    (h : MainFiles e pages hc.H ptr hc.call.mem)
    (layout : StdioLayout hc.E hc.tp R below above) (old : HeapInv hc.E hc.call.mem hc.H) (post : HeapPost hc o H')
    (payload : BytesKept hc.call.mem o.store hc.H.allocs) (allLive : ∀ x∈hc.H.allocs,x∈H'.allocs)
    (static : ∀ x∈openStaticKeep, x∈hc.keep) (rom : ((0x413000:Ptr),0x2de8)∈hc.keep)
    (apart : ∀ k∈hc.keep, ∀ r∈hc.H.regions, NumDisjoint (keepRange k) r.range) (keep : FileHeap.Covered hc.keep ptr 8) :
    MainFiles e pages H' ptr o.store := by
  obtain ⟨r⟩ := h.resource
  obtain ⟨resource,timer⟩ := mainOpenResourcesAfterMalloc post apart keep h.read r h.timer
  refine ⟨roHeap layout old h.ro post rom,literalsHeap h.literals post static,
    mainStreamsAfterMalloc layout old post payload allLive (fun x hx => static x
      (List.mem_append_left _ (List.mem_append_left _ hx))) h.streams,resource,
    coveredReadable post keep (by decide),post.frame.kernel.current.trans h.current,timer,
    post.frame.files.1.trans h.fs,h.image.afterHeap post,h.single.afterHeap post,post.fileFresh h.fresh,?_,h.process.afterHeap h.current post.frame.kernel⟩
  exact (post.mappingAt_pageZero old.1 (by decide : 0<BackingStore.pageSize)).trans h.zero

/-- Stack-only writes before an allocation leave the tokenizer inode, its
    bytes, the readable /t string, FILE resources and page zero unchanged. -/
theorem MainFiles.afterStack {e pages H ptr m m' R below above W}
    (h : MainFiles e pages H ptr m) (layout : StdioLayout e.env e.tp R below above)
    (win : Window m R below above) (sys : HeapSys m) (pathHigh : R.toNat+above≤ptr.toNat)
    (frame : KeptBytes m m' W) (inside : ∀ x∈W, InWindow R below 0 x) : MainFiles e pages H ptr m' := by
  have local_ (x : Range) (hx : x∈W) : InWindow R below above x := by
    obtain ⟨j,low,fit,addr⟩ := inside x hx; exact ⟨j,low,by omega,addr⟩
  have wr (x : Range) (hx : x∈W) : Writable Img.code m x.1 x.2 := by
    obtain ⟨j,low,fit,addr⟩ := inside x hx; rw [addr]; exact win.writeAt low (by omega)
  have low := win.low
  have high := win.high
  have base := layout.stackBase
  have ro : RodataAtLaunch m' := by
    refine ⟨fun p n lo hi => frame.readable (h.ro.access p n lo hi),?_,win.injective.of_space frame.space⟩
    intro p lo hi
    have outside := layout.dataOut (p:=p) (n:=1) (by change p.toNat+1≤0x416fc0+0x1048; omega)
    exact (frame.bytes p (by have := outside.1; omega) (fun x hx => win.outApart outside (local_ x hx))).trans (h.ro.byte p lo hi)
  have load (p : Ptr) (bits : Nat) (hi : p.toNat+bits/8≤dataBase+dataLen) : memLoad m' p bits=memLoad m p bits :=
    frame.load (layout.dataOut hi).1 (fun x hx => win.outApart (layout.dataOut hi) (local_ x hx))
  have literals : OpenLiterals m' :=
    ⟨⟨frame.readable h.literals.mode.tableRead,(load _ _ (by decide)).trans h.literals.mode.tableHead,
      frame.readable h.literals.mode.modeRead,(load _ _ (by decide)).trans h.literals.mode.readMode,
      (load _ _ (by decide)).trans h.literals.mode.binary,(load _ _ (by decide)).trans h.literals.mode.nul⟩,
      (load _ _ (by decide)).trans h.literals.reader⟩
  have streams := h.streams.afterStack frame (stackApartData win.injective (fun x hx => by
    obtain ⟨j,bot,fit,at_⟩ := local_ x hx
    rw [at_,win.at_ bot]; exact ⟨by omega,.inl (by omega)⟩))
  obtain ⟨r⟩ := h.resource
  have path := Llama2c.ReadCheckpoint.kernelRoomKept r frame (fun x hx => win.outApart ⟨h.read.1,.inr pathHigh⟩ (local_ x hx))
  obtain ⟨_,eq⟩ := frame.eq
  exact ⟨ro,literals,streams,path,frame.readable h.read,eq ▸ h.current,eq ▸ h.timer,
    eq ▸ h.fs,h.image.kept frame sys.files wr,h.single.kept frame,frame.space ▸ h.fresh,frame.space ▸ h.zero,h.process.kept frame⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
