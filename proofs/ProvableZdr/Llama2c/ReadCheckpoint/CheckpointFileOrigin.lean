import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointAfterMalloc
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedBytes
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedSpace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRefillOffset

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Composition Mallocng ScratchDepth

abbrev FileMalloc.entry {l} (p : FileMalloc l) := OpenEntry.callMem p.inner true

/-- Resources retained when the one FILE allocation starts. The header frame
    after fopen is reconstructed from these and the allocator's actual output. -/
structure FileOrigin {l} (p : FileMalloc l) (pages : ReadFileVector.Pages) : Prop where
  layout : StdioLayout p.a.E p.a.tp p.a.caller.rsp 2208 488
  window : MapWindow p.entry p.a.caller.rsp
  head : Writable code p.entry ListAdd.head 8
  gs : Writable code p.entry 0x417324 4
  stack : p.a.caller.rsp.toNat + 488 ≤ AddressSpace.userAddressLimit
  fs : word p.a.caller.args 53 = p.a.tp
  config : word p.a.caller.args 12 = p.a.caller.rsp+200
  empty : p.a.old = 0
  single : SingleSpaceId p.entry
  tree : p.entry.fileSystem = l.initial.external.fileSystem
  image : FileImage p.entry l.ports.model pages (Spec.Llama2c.ckptBytes l.body)
  fresh : UnmappedFile (Memory.space p.entry) l.ports.model
  offset : AtOffset p.entry l.ports.model 0

theorem FileMalloc.allocation {l} (p : FileMalloc l) :
    Fdopen.Allocation (p.a.wrap p.inner) p.args p.mid p.J := by
  have native := p.ready.heap p.args p.live p.df
  have f := p.heap.frame
  have broad := widen_frame (c := (p.a.wrap p.inner).heap p.args) (small:=720) (large:=stackScratch)
    (m:=p.mid.store) (H:=p.J) ⟨f.mappings,f.bytes,f.files,f.kernel⟩ native.stack.1 (by decide)
  exact ⟨p.live,{p.heap with frame := ⟨broad.mappings,broad.bytes,broad.files,broad.kernel⟩},p.kept⟩

theorem OpenResult.finished {l} {p : FileMalloc l} {n o r} (opened : p.openResult n o r) (nz : word o.values 0 ≠ 0) :
    Fdopen.Finished (p.a.wrap p.inner) p.mid p.J n := by
  rcases opened.initialized.2.2 with bad|⟨owned,allocs,file,writes⟩
  · exact (nz (opened.same.trans bad.1)).elim
  · exact ⟨owned,allocs,file,writes⟩

private theorem afterInit {l} {p : FileMalloc l} {pages n} (origin : FileOrigin p pages)
    (done_ : Fdopen.Finished (p.a.wrap p.inner) p.mid p.J n) :
    MapWindow n.store p.a.caller.rsp ∧ Writable code n.store 0x417324 4 ∧
    RefillKernel n.store l.ports.model pages (Spec.Llama2c.ckptBytes l.body) l.initial ∧
    AtOffset n.store l.ports.model 0 ∧ UnmappedFile (Memory.space n.store) l.ports.model := by
  let d := (p.a.wrap p.inner).heap p.args
  let c := p.a.caller
  have geo := origin.layout
  have A := p.allocation
  have wi := windowAfter A.heap p.ready.start geo.codeEq geo.instructions origin.window.window geo.stackForeign
  have writable {addr : Ptr} {count : Nat} (fixed : FileHeap.Foreign p.a.E addr count)
      (before : Writable code p.entry addr count) : Writable code p.mid.store addr count := by
    have b : Writable p.a.E.code p.entry addr count := geo.codeEq ▸ before
    exact geo.codeEq ▸ FileHeap.foreignWritable (c:=d) p.ready.start p.heap fixed b geo.instructions
  have top : FileHeap.Foreign p.a.E c.rsp 488 := by
    obtain ⟨r,member,lo,hi⟩ := geo.stackForeign
    have old := origin.window.window
    rw [old.base] at lo hi
    refine ⟨r,member,?_,?_⟩ <;> dsimp only [c] <;> have := old.low <;> omega
  have wr := writable top origin.window.upper
  have hd := writable (show FileHeap.Foreign p.a.E ListAdd.head 8 from ⟨_,geo.dataSeg,by decide,by decide⟩) origin.head
  have gs := writable (show FileHeap.Foreign p.a.E 0x417324 4 from ⟨_,geo.dataSeg,by decide,by decide⟩) origin.gs
  obtain ⟨writes,frame,where_⟩ := fdopenFinishRanges p.child.sp origin.empty A done_
  have hdr := (FileHeap.allocationAccess p.heap.inv done_.owned).2
  change Writable p.a.E.code p.mid.store (word n.values 0) allocationBytes at hdr
  rw [geo.codeEq] at hdr
  have tls := p.heap.errno
  change ErrnoOk p.a.E p.mid.store p.a.tp at tls
  rw [geo.tpEq] at tls
  unfold ErrnoOk at tls
  rw [geo.codeEq] at tls
  have tp : FileHeap.Foreign p.a.E 0x418078 8 := ⟨_,geo.dataSeg,by decide,by decide⟩
  have gap := (alloc_foreign p.heap.inv done_.owned tp).symm
  have outside : Outside c.rsp 2208 488 0x418078 8 := origin.window.tls.fsOut
  have each (r : Range) (hr : r ∈ writes) :
      Writable code p.mid.store r.1 r.2 ∧ Apart p.mid.store 0x418078 8 r.1 r.2 := by
    rcases where_ r hr with part|rfl|⟨j,lo,hi,rfl⟩
    · have rw := hdr.sub part.1 part.2
      exact ⟨rw,p.heap.inj.apart tls.1.1 rw.1 (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part gap)⟩
    · exact ⟨hd,p.heap.inj.apart tls.1.1 hd.1 (by unfold NumDisjoint; decide)⟩
    · exact ⟨wi.writeAt (by omega) lo,wi.outApart outside ⟨j,by omega,by dsimp; omega,rfl⟩⟩
  have self := (frame.load tls.1.1 (fun r hr => (each r hr).2)).trans tls.2.1
  have address : Musl.errnoSlot n.store 0x418078 = 0x4180ac := by unfold Musl.errnoSlot; rw [self]; rfl
  have m : MapWindow n.store c.rsp :=
    ⟨wi.of_space frame.space,frame.writable wr,⟨frame.readable tls.1,outside,address ▸ frame.writable tls.2.2.2,
      address ▸ (origin.window.errno ▸ origin.window.tls.errnoOut)⟩,self⟩
  have im := (origin.image.afterHeap (c:=d) p.heap).kept frame p.heap.sys.files (fun r hr => (each r hr).1)
  have tree : n.store.fileSystem = p.mid.store.fileSystem := by obtain ⟨_,eq⟩ := frame.eq; rw [eq]
  refine ⟨m,frame.writable gs,⟨p.heap.sys.of_kept frame,
    ((origin.single.afterHeap (c:=d) p.heap).kept frame).onlyCurrent,tree.trans (p.heap.frame.files.1.trans origin.tree),im⟩,
    (origin.offset.afterHeap p.heap.frame).kept frame,?_⟩
  exact frame.space ▸ p.heap.fileFresh origin.fresh

theorem FileOrigin.openFrame {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    {n o r} (opened : p.openResult n o r) (nz : word o.values 0 ≠ 0) :
    OpenFrame p.a.E o 488 l.initial l.ports.model pages l.body := by
  obtain ⟨frame,gs,regular,offset,fresh⟩ := afterInit origin (opened.finished nz)
  have time := opened.times nz
  have view : Memory.space o.store = Memory.space n.store := congrArg (·.getD {}) time.memory.1
  have W := frame.ofMemory view (Musl.memLoad_of_memory time.memory.1 time.memory.2.1 _ _)
  have sp : slot o.values = p.a.caller.rsp := by unfold slot; rw [opened.post.1.2.1]; bv_omega
  have fs : word o.values 53 = p.a.tp := (congrArg Prod.fst opened.post.1.2.2.2.2.2.2.2.2).trans origin.fs
  have cfg := opened.post.1.2.2.2.2.1.trans origin.config
  have address : (p.a.caller.rsp+200).toNat = p.a.caller.rsp.toNat+200 := W.addr (i:=200) (by decide)
  have k := regular.expired time
  refine ⟨⟨sp ▸ W.window,?_,sp ▸ ?_,by decide,sp ▸ origin.stack,?_,?_,k.single,k.tree,k.image,
    view ▸ fresh,offset.expired time⟩,?_,?_,?_,Musl.Stdio.Exit.writableOfSpace view gs⟩
  · rw [sp,fs]; exact origin.layout
  · simpa using W.write (i:=0) (n:=96) (by decide) (by decide)
  · rw [sp,fs,origin.layout.tpEq]; exact W.tls
  · rw [fs,origin.layout.tpEq]; exact W.errno
  · rw [sp,cfg,address]; omega
  · rw [sp,cfg,address]; omega
  · rw [cfg]; exact W.write (by decide : 200 < 488) (by decide : 200+28 ≤ 488)

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
