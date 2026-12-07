import ProvableZdr.Llama2c.ReadCheckpoint.OpenedHeap
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderHeap
import ProvableZdr.Llama2c.ReadCheckpoint.ReadInvariant

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- Parameters shared by the one checkpoint FILE from fopen to fclose. -/
structure ReaderFile where
  session : Session
  E : HeapEnv
  tp : Ptr
  above : Nat
  phase : InputPhase
  tid : Tid
  initial : HeapState

/-- The allocator and the open-file list use the same heap. The calling
frame retains the size destination and FS base across every header call. -/
structure FileLive (q : ReaderFile) (H : HeapState) (ptr rsp fs size : Ptr) (m : KernelData) : Prop where
  layout : StdioLayout q.E q.tp rsp 2208 q.above
  heap : HeapHere q.E H q.tp (closeKeep rsp q.above) m rsp 2208 q.above
  stdio : StdioInv q.session (FileHeap.owns H) [⟨ptr,.checkpoint⟩] q.phase m
  top : 8≤q.above
  sizeIn : Within (size,8) (windowRange rsp 2208 q.above)
  sizeWrite : Writable code m size 8
  returnWrite : Writable code m rsp 8
  align : rsp.toNat % 16=8
  fsEq : fs=q.tp
  current : m.current=some q.tid
  charge : FileCharge q.initial H

namespace FileLive
variable {q H ptr rsp fs size m} (h : FileLive q H ptr rsp fs size m)
include h

theorem owned : (ptr,allocationBytes)∈H.allocs :=
  (h.stdio.heapFiles ⟨ptr,.checkpoint⟩ (List.mem_singleton_self _)).2.1

theorem stackApart {ws} (pieces : ∀ x∈ws, Within x (windowRange rsp 2208 q.above)) :
    StackApart m [⟨ptr,.checkpoint⟩] ws :=
  checkpointStackApart h.layout h.heap.inv h.heap.window h.stdio pieces

theorem push (pc : Ptr) : FileLive q H ptr rsp fs size (memStore m rsp pc) := by
  have frame := KeptBytes.store m rsp pc
  have slotIn : InWindow rsp 2208 q.above (rsp,8) := ⟨0,by decide,by simpa using h.top,by simp⟩
  have inside : ∀ x∈[(rsp,64/8)], InWindow rsp 2208 q.above x :=
    fun x hx => List.mem_singleton.mp hx ▸ slotIn
  have away := h.stackApart (fun x hx => HeapHere.within h.heap.window (inside x hx))
  exact {h with
    sizeWrite := frame.writable h.sizeWrite
    returnWrite := frame.writable h.returnWrite
    heap := h.heap.kept frame inside
    stdio := h.stdio.afterStack frame away
    current := (currentOfKept frame).trans h.current}

end FileLive

/-- State at a reader return PC. RBX identifies the FILE after a header
read, while fopen initially returns the new FILE in RAX. -/
def LiveBoundary (q : ReaderFile) (fp : Ptr) (v : Regs) (m : KernelData) : Prop :=
  ∃ H, FileLive q H fp (slot v) (word v 53) (word v 13) m

def AtFileCall (q : ReaderFile) (c : Call) (fp : Ptr) : Prop :=
  ∃ H, FileLive q H fp c.rsp (word c.args 53) (word c.args 13) c.mem

theorem CheckpointItem.liveAtReturn {q : ReaderFile} {c initial id pages body pos o rs}
    (it : CheckpointItem c q.above initial id pages body pos) (input : AtFileCall q c (Fread.fp c))
    (post : Fread.regularSpec.post c o rs) : LiveBoundary q (word o.values 3) o.values o.store := by
  obtain ⟨H,h⟩ := input
  have done_ := it.returnedState post
  have fs : word o.values 53=word c.args 53 := congrArg Prod.fst post.1.2.2.2.2.2.2.2.2
  have ptr : word o.values 3=Fread.fp c := post.1.2.2.1.trans it.rbx
  have rsp : slot o.values=c.rsp := by unfold slot; rw [post.1.2.1]; bv_omega
  have size : word o.values 13=word c.args 13 := post.1.2.2.2.2.2.1
  have errno : Musl.errnoSlotOf c.args c.mem=0x4180ac := by
    change memLoad c.mem (word c.args 53) 64+0x34=_
    rw [h.fsEq,h.heap.errno.2.1,h.layout.tpEq]; rfl
  refine ⟨H,?_⟩
  rw [fs,rsp,ptr,size]
  exact {h with
    sizeWrite := Musl.Stdio.Exit.writableOfSpace done_.view h.sizeWrite
    returnWrite := Musl.Stdio.Exit.writableOfSpace done_.view h.returnWrite
    heap := it.heapAtReturn h.heap h.fsEq h.owned post
    stdio := it.stdioAfter h.stdio errno post
    current := done_.currentEntry.trans h.current}

theorem CheckpointItem.liveAfter {q : ReaderFile} {c initial id pages body pos o rs}
    (it : CheckpointItem c q.above initial id pages body pos) (input : AtFileCall q c (Fread.fp c))
    (post : Fread.regularSpec.post c o rs) (_ok : word o.values 0=1) : LiveBoundary q (word o.values 3) o.values o.store := it.liveAtReturn input post

theorem AtEntry.openedLive {c initial entryTid body s E H tp above phase tid v m rs}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304)
    (sizeIn : Within (word c.args 9,8) (windowRange (atFopen c).rsp 2208 (above+96)))
    (sizeWrite : Writable code c.mem (word c.args 9) 8)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0≠0) : LiveBoundary ⟨s,E,tp,above+96,phase,tid,H⟩ (word v 0) v m := by
  obtain ⟨H',charge,here,_,cur,stdio⟩ := entry.openedHeap full foreign below opened nz
  have sp : slot v=(atFopen c).rsp := by
    have restored : word v 4=(atFopen c).rsp+8 := opened.1.1.2.1
    unfold slot; rw [restored]; bv_omega
  have fs : word v 53=tp := (congrArg Prod.fst opened.1.1.2.2.2.2.2.2.2.2).trans entry.fs
  have sz : word v 13=word c.args 9 := opened.1.1.2.2.2.2.2.1
  have offset : ((atFopen c).rsp).toNat=c.rsp.toNat-96 := full.at_ (k:=96) (by decide)
  have ranges : windowRange (atFopen c).rsp 2208 (above+96)=windowRange c.rsp 2304 above := by
    apply Prod.ext
    · change c.rsp-96-2208=c.rsp-2304; bv_omega
    · change 2208+(above+96)=2304+above; omega
  have wr := entry.openedWritable opened nz full foreign (ranges ▸ sizeIn) sizeWrite
  have link : Writable code m (atFopen c).rsp 8 := (entry.openedWindow opened nz full foreign).writeAt (k:=96) (by decide) (by decide)
  refine ⟨H',?_⟩
  rw [sp,sz]
  exact ⟨entry.closeLayout full foreign below,here,stdio,by dsimp; omega,sizeIn,wr,link,by rw [offset]; have := entry.align; have := full.low; omega,fs,cur,charge⟩

end ProvableZdr.Llama2c.ReadCheckpoint
