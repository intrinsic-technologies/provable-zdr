import ProvableZdr.Llama2c.Main.Cleanup.TransformerDescriptor
import ProvableZdr.Llama2c.Main.Cleanup.TransformerRelease

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

/-- Native resources between release calls. The source stays fixed when a
    rejected free leaves an allocation alive or when an unmap splits a VMA. -/
structure Retained (l : Launch) (source : KernelState) (base : BitVec 64) (keep : List Range)
    (pages : Nat) (fileOpen : Bool) (m : KernelData) (H : HeapState) : Prop where
  heap : HeapHere (heapEnv l) H 0x418078 keep m (base+968) 32712 56
  warm : H.ctx.initDone≠0
  charge : H.dataPages=pages
  current : m.current=some l.tid
  timers : Free.ReturnTimers m l.tid
  kernel : KernelFacts l {source with external:=m}
  words : BytesKept source.external m keep
  allocations : BytesKept source.external m H.allocs
  files : Ladder.FileSystemUnchanged source {source with external:=m}
  permissions : ReleasePermissions (heapEnv l) source.external m
  image : ReleaseImage source.external m
  pipeBefore : ∀ {id q}, m.pipe? id=some q → source.external.pipe? id=some q
  checkpoint : fileOpen=true → Musl.Stdio.DescriptorIs m 3 (.file l.ports.model)

namespace Retained

private theorem filesTrans {s : KernelState} {a b : KernelData}
    (old : Ladder.FileSystemUnchanged s {s with external:=a})
    (new_ : Ladder.FileSystemUnchanged {s with external:=a} {s with external:=b}) :
    Ladder.FileSystemUnchanged s {s with external:=b} :=
  ⟨new_.1.trans old.1,fun p hp i hi => (new_.2 p (old.1 ▸ hp) i hi).trans (old.2 p hp i hi)⟩

theorem start {l source base H keep} (h : HeapHere (heapEnv l) H 0x418078 keep source.external (base+968) 32712 56)
    (warm : H.ctx.initDone≠0) (cur : source.external.current=some l.tid)
    (kernel : KernelFacts l source) (fd : Musl.Stdio.DescriptorIs source.external 3 (.file l.ports.model)) :
    Retained l source base keep H.dataPages true source.external H :=
  ⟨h,warm,rfl,cur,.ofState kernel.timers,kernel,ByteFrame.keptRefl _ keep,ByteFrame.keptRefl _ H.allocs,
    ⟨rfl,fun _ _ _ _ => rfl⟩,ReleasePermissions.ofSpace rfl,
    ⟨ByteFrame.keptRefl _ _,h.window.injective⟩,fun h => h,fun _ => fd⟩

/-- A destructor's spills and return-address pushes lie below the top of
    main's saved stack window and outside every live allocation. -/
theorem store {l s base keep pages fileOpen m k H W} (res : Resources l s base)
    (old : Retained l s base keep pages fileOpen m H) (edit : KeptBytes m k W)
    (inside : ∀ w∈W, ∃ j, j≤32712 ∧ w.2≤j ∧ w.1=base+968-BitVec.ofNat 64 j)
    (apart : ∀ r∈keep, ∀ w∈W, NumDisjoint r w) : Retained l s base keep pages fileOpen k H := by
  have frame (r) (hr : r∈W) : InWindow (base+968) 32712 56 r := by
    obtain ⟨j,hj,len,pos⟩ := inside r hr
    exact ⟨j,hj,by omega,pos⟩
  have low (w) (hw : w∈W) := (HeapHere.offWindow old.heap.stackOff old.heap.window (frame w hw)).low
  have writable (w) (hw : w∈W) : Writable Img.code m w.1 w.2 := by
    obtain ⟨j,hj,len,pos⟩ := inside w hw
    rw [pos]; exact old.heap.window.writeAt hj len
  have wordBytes := ByteFrame.keptApart edit old.heap.window.injective (R:=keep)
    (fun r hr => Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right 1 r.2) _) (old.heap.keepMapped r hr).1) low apart
  have allocBytes := ByteFrame.keptApart edit old.heap.window.injective (R:=H.allocs)
    (fun _ hr => (Musl.Stdio.FileHeap.allocationAccess old.heap.inv hr).1.1) low (fun r hr w hw => by
      obtain ⟨j,hj,len,pos⟩ := inside w hw
      rw [show w=(w.1,w.2) from rfl,pos]
      exact alloc_foreign old.heap.inv hr (old.heap.window.foreignAt res.foreignStack hj (by omega)))
  have physical := (CallMem.of_kept edit old.heap.window.injective old.heap.sys.files
    (old.heap.sys.space.imp fun _ a => a.1) writable (fun _ => False)).files
  refine ⟨old.heap.kept edit frame,old.warm,old.charge,?_,?_,?_,ByteFrame.keptTrans old.words wordBytes,
    ByteFrame.keptTrans old.allocations allocBytes,filesTrans old.files physical,
    old.permissions.trans (.ofSpace edit.space),old.image.trans ⟨ByteFrame.keptApart edit old.heap.window.injective
      (fun r hr => Nat.le_trans (imageTop r hr) (by decide)) low (fun r hr w hw => imageBelowStack res (frame w hw) r hr),
      old.heap.window.injective.of_space edit.space⟩,?_,?_⟩
  · obtain ⟨_,rfl⟩ := edit.eq; exact old.current
  · obtain ⟨_,rfl⟩ := edit.eq
    apply Free.ReturnTimers.ofState (s:={s with external:=_})
    exact old.timers {s with external:=m} (.refl _)
  · apply BuildTokenizerSampler.kernelOnMain (s:={s with external:=m}) old.kernel _ edit.nextPage
    obtain ⟨_,rfl⟩ := edit.eq; rfl
  · obtain ⟨_,rfl⟩ := edit.eq; exact old.pipeBefore
  · obtain ⟨_,rfl⟩ := edit.eq; exact old.checkpoint

/-- A native free removes exactly the recorded pointer, keeps every other
    allocation byte, charges no data pages and retains fd 3 if still open. -/
theorem release {l s base keep child pages fileOpen H J} {d : Call} {o} (res : Resources l s base)
    (old : Retained l s base keep pages fileOpen d.mem H)
    (h : HeapHere (heapEnv l) H 0x418078 child d.mem (base+968) 32712 56)
    (part : ∀ r∈keep, r∈child) {offset : Nat} (distance : offset≤992) (sp : d.rsp=base+968-BitVec.ofNat 64 offset)
    (post : HeapPost ⟨d,heapEnv l,H,0x418078,child⟩ o J freeScratch none)
    (removed : J.allocs=H.allocs.filter (·.1 != word d.args 7)) (live : BytesKept d.mem o.store J.allocs) :
    Retained l s base keep pages fileOpen o.store J := by
  have rebuilt := heapAfterFree res h old.warm post
  let seed := {s with external:=d.mem}
  refine ⟨{rebuilt with keepOff:=fun r hr => rebuilt.keepOff r (part r hr),
                        keepMapped:=fun r hr => rebuilt.keepMapped r (part r hr)},
    post.free_initDone old.warm,(show J.dataPages=H.dataPages from post.charge).trans old.charge,
    post.frame.current.trans old.current,.ofHeap (s:=seed) old.current (old.timers seed (.refl _)) post.frame.kernel,
    kernelAfterHeap old.kernel old.current h.inv.1 rfl rfl rfl post,
    ByteFrame.keptTrans old.words (ByteFrame.keptMono post.keep part),
    ByteFrame.keptTrans (ByteFrame.keptMono old.allocations (fun _ hr => (List.mem_filter.mp (removed ▸ hr)).1)) live,
    filesTrans old.files post.frame.files,old.permissions.trans (.ofPermissions (.heap h.inv post)),
    old.image.trans (ReleaseImage.ofHeap (l:=l) rfl rfl h.inv post (imageFloor res distance sp)),
    (fun seen => old.pipeBefore (by unfold KernelData.pipe? at seen ⊢; rwa [post.frame.pipes] at seen)),?_⟩
  intro open_
  obtain ⟨table,e,f,selected,slot,found,kind⟩ := old.checkpoint open_
  exact ⟨table,e,f,post.frame.currentFileTable.trans selected,slot,post.frame.openFile_static found (.inl ⟨_,kind⟩),kind⟩

/-- The checkpoint is the only range dropped at the munmap wrapper. Its
    physical file bytes and every surviving allocation remain available. -/
theorem unmap {l s base keep pages H J p d o} (res : Resources l s base)
    (model : MappedModel l H s.external p) (old : Retained l s base keep pages true (Call.mem d) J)
    (mapped : (p,mappingLength)∈keep) (part : ∀ r∈mainKeep base, r∈keep)
    (effect : CheckpointEffect d p o) (sp : d.rsp=base-24) (fs : word d.args 53=0x418078) :
    Retained l s base (mainKeep base) pages true o.store J := by
  let seed := {s with external:=d.mem}
  have kernel := effect.memory.kernel
  have enlarged := bankHere res old.heap false
  have retained (r) (hr : r∈protectedRanges base false (mainKeep base)) : r∈protectedRanges base false keep := by
    rcases List.mem_append.mp hr with saved_|main
    · exact List.mem_append_left _ saved_
    · exact List.mem_append_right _ (part r main)
  have bytes := mappingBytes res model effect enlarged retained sp fs
  refine ⟨mappingAfter res model old.heap effect sp fs mapped old.warm part (fun r hr => mappingApart res model (List.mem_append_right _ hr)),
    old.warm,old.charge,kernel.current.trans old.current,
    .ofHeap (s:=seed) old.current (old.timers seed (.refl _)) kernel,
    kernelAfterKept old.kernel old.current kernel effect.sys (mappingLow model effect old.kernel.low),
    ByteFrame.keptTrans (ByteFrame.keptMono old.words part) (ByteFrame.keptMono bytes fun _ hr => List.mem_append_right _ hr),
    ByteFrame.keptTrans old.allocations (mappingAllocations res model effect old.heap mapped sp fs),
    filesTrans old.files effect.memory.files,old.permissions.trans (.ofPermissions (mappingPermissions model effect)),
    old.image.trans (mappingImage res model effect old.heap sp fs),
    (fun seen => old.pipeBefore (by unfold KernelData.pipe? at seen ⊢; rwa [kernel.pipes] at seen)),?_⟩
  intro open_
  obtain ⟨table,e,f,selected,slot,found,kind⟩ := old.checkpoint open_
  exact ⟨table,e,f,kernel.currentFileTable.trans selected,slot,kernel.openFile_static found (.inl ⟨_,kind⟩),kind⟩

/-- Compose a physical successful regular close with the retained native
    frame and drop the descriptor obligation before entering free_run_state. -/
theorem close {l s base pages H d o rs}
    (old : Retained l s base (mainKeep base) pages true (Call.mem d) H)
    (after_ : DescriptorReturn l base H d o rs) :
    Retained l s base (mainKeep base) pages false o.store H :=
  ⟨{after_.heap with keepOff:=fun r hr => after_.heap.keepOff r (List.mem_append_right _ hr),
                     keepMapped:=fun r hr => after_.heap.keepMapped r (List.mem_append_right _ hr)},
    old.warm,old.charge,after_.current,after_.timers,after_.kernel s old.kernel,
    ByteFrame.keptTrans old.words (ByteFrame.keptMono after_.bytes fun _ hr => List.mem_append_right _ hr),
    ByteFrame.keptTrans old.allocations after_.allocations,filesTrans old.files after_.files,
    old.permissions.trans (.ofSpace after_.space),
    old.image.trans after_.image,
    fun seen => old.pipeBefore (after_.pipeBefore seen),fun h => nomatch h⟩

end Retained
end ProvableZdr.Llama2c.Main.Cleanup.Transformer
