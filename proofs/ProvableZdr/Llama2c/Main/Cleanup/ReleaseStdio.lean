import ProvableZdr.Llama2c.Main.Cleanup.Resources
import ProvableZdr.Llama2c.MapWeights.ReaderFrame
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords
import ProvableZdr.Llama2c.Game.Carry

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Musl.Stdio Mallocng Llama2c.Calls

private abbrev streams : List (Ptr × Musl.Stdio.FileKind) := [(stdin,.stdin),(stdout,.stdout),(stderr,.stderr)]

private theorem imageData {l p n} (lo : 0x416fa0 ≤ BitVec.toNat (w:=64) p)
    (hi : p.toNat+n ≤ 0x416fa0+0x1220) : FileHeap.Foreign (heapEnv l) p n :=
  ⟨(0x416fa0,0x1220), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),lo,hi⟩

private theorem streamBounds : ∀ x∈streams, (0x416fa0≤x.1.toNat ∧ x.1.toNat+Musl.Stdio.fileBytes≤0x416fa0+0x1220) ∧
    0x416fa0≤(x.2.buffer x.1).toNat ∧ (x.2.buffer x.1).toNat+x.2.capacity≤0x416fa0+0x1220 := by decide +kernel

private theorem globals : ∀ x∈Refill.globalWords, 0x416fa0≤x.1.toNat ∧ x.1.toNat+x.2/8≤0x416fa0+0x1220 := by decide +kernel

def releaseImageRanges : List Range := [(0x413000,0x2de8),(0x416fd8,8)]

/-- The loader image bytes used by later libc calls and their physical separation. -/
structure ReleaseImage (m k : KernelData) : Prop where
  bytes : BytesKept m k releaseImageRanges
  inj : AllInjective k

theorem ReleaseImage.trans {a b c} (ab : ReleaseImage a b) (bc : ReleaseImage b c) : ReleaseImage a c :=
  ⟨fun r h i hi => (bc.bytes r h i hi).trans (ab.bytes r h i hi),bc.inj⟩

/-- The fixed image ranges are outside the heap, errno and the scratch stack
    at this allocator entry. The proof applies to each allocator request. -/
theorem ReleaseImage.ofHeap {l : Launch} {c : HeapCall} {o H depth req}
    (env : c.E=heapEnv l) (tp : c.tp=0x418078) (inv : HeapInv c.E c.call.mem c.H)
    (post : HeapPost c o H depth req) (floor : 0x416fe0≤(scratchBase c depth).toNat) :
    ReleaseImage c.call.mem o.store := by
  refine ⟨?_,post.inj⟩
  intro r member i hi
  have region : FileHeap.Foreign c.E r.1 r.2 ∧ r.1.toNat+r.2≤0x416fe0 := by
    rw [env]
    rcases List.mem_cons.mp member with rfl|one
    · exact ⟨⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),by decide,by decide⟩,by decide⟩
    · obtain rfl := List.mem_singleton.mp one
      exact ⟨imageData (by decide) (by decide),by decide⟩
  have low := Nat.le_trans region.2 (by decide : 0x416fe0≤Memory.userLimit)
  have addr := toNat_add_ofNat low hi
  apply post.frame.bytes
  · rw [addr]; omega
  · rw [addr]; exact FileHeap.offHeap inv post region.1 i hi
  · intro w hw
    simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hw
    rw [addr]
    have bound := region.2
    rcases hw with rfl|rfl|rfl
    · change ¬ (0x417400≤r.1.toNat+i ∧ _); omega
    · rw [tp]; change ¬ (0x4180ac≤r.1.toNat+i ∧ _); omega
    · change ¬ ((scratchBase c depth).toNat≤r.1.toNat+i ∧ _); omega

/-- Foreign-region and code mapping preservation needed to transport static
    stdio across cleanup steps, including regular-file closes that may drop
    unopened pipes. -/
structure ReleasePermissions (E : HeapEnv) (m next : KernelData) : Prop where
  foreign : ∀ {p n}, FileHeap.Foreign E p n → ∀ i<n,
    (Memory.space next).mappingAt? (p.toNat+i) = (Memory.space m).mappingAt? (p.toNat+i)
  code : ∀ a∈E.code, (Memory.space next).mappingAt? a.1.toNat = (Memory.space m).mappingAt? a.1.toNat

theorem ReleasePermissions.ofPermissions {E m next} (h : ProvableZdr.Llama2c.MapWeights.Permissions E m next) :
    ReleasePermissions E m next := ⟨h.foreign,h.code⟩

theorem ReleasePermissions.ofSpace {E m next} (h : Memory.space next = Memory.space m) :
    ReleasePermissions E m next := ⟨fun _ _ _ => by rw [h],fun _ _ => by rw [h]⟩

theorem ReleasePermissions.trans {E m n k} (h : ReleasePermissions E m n) (j : ReleasePermissions E n k) :
    ReleasePermissions E m k :=
  ⟨fun f i hi => (j.foreign f i hi).trans (h.foreign f i hi),
   fun a ha => (j.code a ha).trans (h.code a ha)⟩

theorem ReleasePermissions.readable {E m next p n} (h : ReleasePermissions E m next) (f : FileHeap.Foreign E p n)
    (rd : Readable m p n) : Readable next p n := by
  refine ⟨rd.1,?_⟩
  intro i hi
  obtain ⟨mp,at_,perm⟩ := rd.2 i hi
  exact ⟨mp,(h.foreign f i hi).trans at_,perm⟩

theorem ReleasePermissions.writable {E m next p n} (h : ReleasePermissions E m next) (f : FileHeap.Foreign E p n)
    (wr : Writable E.code m p n) : Writable E.code next p n := by
  refine ⟨wr.1,?_,?_⟩
  · intro i hi
    obtain ⟨mp,at_,perm⟩ := wr.2.1 i hi
    exact ⟨mp,(h.foreign f i hi).trans at_,perm⟩
  · intro a ha i hi j hj cell src
    obtain rfl : i=0 := by omega
    have same (x : Nat) (e : (Memory.space next).mappingAt? x=(Memory.space m).mappingAt? x) :
        Memory.location (Memory.space next) x=Memory.location (Memory.space m) x := by
      simp only [Memory.location,AddressSpace.resolve,e]
    have atCode : a.1+BitVec.ofNat 64 0=a.1 := by simp
    have codeLoc := same _ (h.code a ha)
    have dataLoc := same _ (h.foreign f j hj)
    have addr := toNat_add_ofNat wr.1 hj
    rw [atCode,codeLoc] at src
    rw [addr,dataLoc,←addr]
    exact wr.2.2 a ha 0 (by decide) j hj cell (by simpa only [BitVec.add_zero] using src)

theorem ReleaseImage.columnsOf {l s H k} (img : ReleaseImage s.external k) (before : Concrete.StdioInv l s H)
    (access : ReleasePermissions (heapEnv l) s.external k) :
    RodataAtLaunch k ∧ memLoad k 0x416fd8 64=0x40ef2c := by
  refine ⟨⟨?_,?_,img.inj⟩,?_⟩
  · intro a n lo hi
    exact access.readable ⟨(0x413000,0x2de8),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),lo,hi⟩
      (before.rodata.access _ _ lo hi)
  · intro a lo hi
    have one := img.bytes (0x413000,0x2de8) List.mem_cons_self (a.toNat-0x413000) (by change _<0x2de8; omega)
    have eqn : (0x413000 : BitVec 64)+BitVec.ofNat 64 (a.toNat-0x413000)=a := by bv_omega
    rw [show ((0x413000,0x2de8) : Range).1=0x413000 from rfl,eqn] at one
    exact one.trans (before.rodata.byte _ lo hi)
  · have word_ := FileHeap.fieldKept (p:=0x416fd8) (n:=8) (off:=0) (bits:=64) img.bytes
      (by decide : ((0x416fd8,8) : Range)∈releaseImageRanges) (by decide)
    simpa only [field,BitVec.add_zero] using word_.trans (by simpa only [field,BitVec.add_zero] using before.gotFdopen)

theorem ReleaseImage.columns {l s H k} (img : ReleaseImage s.external k) (before : Concrete.StdioInv l s H)
    (access : ProvableZdr.Llama2c.MapWeights.Permissions (heapEnv l) s.external k) :
    RodataAtLaunch k ∧ memLoad k 0x416fd8 64=0x40ef2c :=
  img.columnsOf before (.ofPermissions access)

/-- The three static FILE objects and the bound on buffered and emitted output. A pipe
    that remains selected has the same queued bytes across this interval. -/
theorem stdioAfterReleaseOf {l H s z J} (files : Concrete.StdioInv l s H)
    (access : ReleasePermissions (heapEnv l) s.external z.external)
    (bytes : BytesKept s.external z.external FileHeap.staticRanges)
    (image : ReleaseImage s.external z.external)
    (pipes : PipeFrame l z)
    (queue : ∀ id, (∃ q, z.external.pipe? id=some q) →
      Llama2c.pipeBytes z id=Llama2c.pipeBytes s id) : Concrete.StdioInv l z J := by
  have keepFile {p k} (member : (p,k)∈streams) : (p,Musl.Stdio.fileBytes)∈FileHeap.staticRanges := by
    simp only [streams,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have field_ {p k} (member : (p,k)∈streams) (off bits : Nat) (fit : off+bits/8≤fileBytes) :
      field z.external p off bits=field s.external p off bits := by
    exact FileHeap.fieldKept bytes (keepFile member) fit
  have rep {p k} (member : (p,k)∈streams) (f : FileRep s.external p k) : FileRep z.external p k := by
    obtain ⟨⟨lo,hi⟩,blo,bhi⟩ := streamBounds _ member
    have obj := imageData (l:=l) lo hi
    have buf := imageData (l:=l) blo bhi
    exact f.words (access.readable obj f.readable) (access.writable obj f.writable) (access.readable buf f.bufRead) (access.writable buf f.bufWrite)
      (fun off bits listed => field_ member off bits (repWordsFit _ listed).2)
  have global {p bits} (member : (p,bits)∈Refill.globalWords) :
      FileHeap.Foreign (heapEnv l) p (bits/8) ∧ memLoad z.external p bits=memLoad s.external p bits := by
    obtain ⟨lo,hi⟩ := globals (p,bits) member
    obtain ⟨base,len,off,listed,eq,fit⟩ := FileHeap.staticWordsCovered member
    refine ⟨imageData (l:=l) lo hi,?_⟩
    rw [eq]; exact FileHeap.fieldKept bytes listed fit
  have cell {p bits} {v : BitVec bits} (member : (p,bits)∈Refill.globalWords)
      (h : Readable s.external p (bits/8) ∧ memLoad s.external p bits=v) :
      Readable z.external p (bits/8) ∧ memLoad z.external p bits=v :=
    ⟨access.readable (global member).1 h.1,(global member).2.trans h.2⟩
  have head_ := global (by decide : (0x4177c0,64)∈Refill.globalWords)
  have head0 := head_.2.trans files.noFiles
  have inp := field_ (by decide : (stdin,Musl.Stdio.FileKind.stdin)∈streams)
  have out := field_ (by decide : (stdout,Musl.Stdio.FileKind.stdout)∈streams)
  have err := field_ (by decide : (stderr,Musl.Stdio.FileKind.stderr)∈streams)
  have pending {p : Ptr} (fields : ∀ off bits : Nat, off+bits/8≤fileBytes → field z.external p off bits=field s.external p off bits) :
      filePending z p=filePending s p := by
    change (field z.external p 40 64).toNat - (field z.external p 56 64).toNat =
      (field s.external p 40 64).toNat - (field s.external p 56 64).toNat
    rw [fields 40 64 (by decide),fields 56 64 (by decide)]
  refine ⟨rep (by decide) files.staticIn,rep (by decide) files.staticOut,rep (by decide) files.staticErr,?_,
    cell (by decide : (0x417361,8)∈Refill.globalWords) files.threads,cell (by decide : (0x417363,8)∈Refill.globalWords) files.locks,cell (by decide : (0x4177b8,32)∈Refill.globalWords) files.listLock,
    ⟨access.readable head_.1 files.listHead.1,access.writable head_.1 files.listHead.2⟩,
    ⟨[],head0,by simp,by simp,by decide,by simp,by simp,by simp⟩,?_,?_,pipes,?_,head0,
    (image.columnsOf files access).1,(image.columnsOf files access).2⟩
  · intro pair member
    apply cell (p:=pair.1) (bits:=64) (v:=pair.2) _ (files.references pair member)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [queue _ pipes.source]; exact files.input
  · intro eof
    rw [inp 0 32 (by decide)] at eof
    obtain ⟨empty_,cursors⟩ := files.eof eof
    exact ⟨(queue _ pipes.source).trans empty_,(inp 8 64 (by decide)).trans (cursors.trans (inp 16 64 (by decide)).symm)⟩
  · change (Llama2c.pipeBytes z l.ports.sink).length + filePending z stdout + filePending z stderr ≤ _
    rw [queue _ (pipes.sink.imp fun _ h => h.1), pending out, pending err]; exact files.budget

theorem stdioAfterRelease {l H s z J} (files : Concrete.StdioInv l s H)
    (access : ProvableZdr.Llama2c.MapWeights.Permissions (heapEnv l) s.external z.external)
    (bytes : BytesKept s.external z.external FileHeap.staticRanges)
    (image : ReleaseImage s.external z.external)
    (pipes : PipeFrame l z)
    (queue : ∀ id, (∃ q, z.external.pipe? id=some q) →
      Llama2c.pipeBytes z id=Llama2c.pipeBytes s id) : Concrete.StdioInv l z J :=
  stdioAfterReleaseOf files (.ofPermissions access) bytes image pipes queue

end ProvableZdr.Llama2c.Main.Cleanup
