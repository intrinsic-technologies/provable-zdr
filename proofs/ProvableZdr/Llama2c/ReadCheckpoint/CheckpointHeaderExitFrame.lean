import ProvableZdr.Llama2c.CallLegs.Shutdown
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderExitMemory
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointStaticWindows

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng

/-- Fread's scratch, destination, checkpoint FILE allocation and errno all
    miss the fini-array, lock, thread ID and the four static FILE cursors. -/
theorem TimerItem.exitMemory {c above E H tp keep initial inode pages body pos o rs}
    (it : TimerItem c above initial inode pages body pos)
    (heap : HeapHere E H tp keep c.mem c.rsp 2208 above)
    (layout : StdioLayout E tp c.rsp 2208 above)
    (fs : word c.args 53 = tp) (owned : (Fread.fp c,allocationBytes) ∈ H.allocs)
    (post : Fread.Timer.regularSpec.post c o rs) : ExitMemoryFrame c.mem o.store := by
  let win := it.room.window
  have same := (it.returnedState post).view
  have words := it.frameAtReturn post
  have errno : Musl.errnoSlotOf c.args c.mem=0x4180ac := by
    change memLoad c.mem (word c.args 53) 64+0x34=0x4180ac
    rw [fs,heap.errno.2.1,layout.tpEq]; decide
  refine ⟨fun _ _ _ => Musl.Stdio.Exit.readableOfSpace same,Musl.Stdio.Exit.writableOfSpace same,
    Musl.Stdio.Exit.readableOfSpace same,Musl.Stdio.Exit.writableOfSpace same,?_⟩
  intro p bits member rd
  have lo : 0x416fa0≤p.toNat := (exitWordBounds _ member).1
  have hi : p.toNat+bits/8≤0x4180ac := (exitWordBounds _ member).2
  have far : FileHeap.Foreign E p (bits/8) := ⟨_,layout.dataSeg,lo,Nat.le_trans hi (by decide)⟩
  have away := (alloc_foreign heap.inv owned far).symm
  have floor := layout.stackBase
  have sp := win.low
  apply words.load (Basic.Frame.Mapped.of_readable rd)
  intro dest written
  simp only [Basic.Frame.freadWrites,List.mem_cons,List.not_mem_nil,or_false] at written
  rcases written with rfl|rfl|rfl|rfl
  · apply win.injective.apart rd.1 (win.readAt (k:=256) (n:=256) (by decide) (Nat.le_add_right ..)).1
    left; change p.toNat+bits/8≤(c.rsp-BitVec.ofNat 64 256).toNat
    rw [win.at_ (by decide)]; omega
  · exact win.injective.apart rd.1 it.room.allocated.1 away
  · apply win.injective.apart rd.1 it.room.destWrite.1
    left; change p.toNat+bits/8≤(Fread.dst c).toNat; have := it.room.destLow; omega
  · rw [errno]; exact win.injective.apart rd.1 (by decide) (.inl hi)

theorem TimerItem.exitMemoryPush {c above E H tp keep initial inode pages body pos o rs w}
    (it : TimerItem c above initial inode pages body pos)
    (heap : HeapHere E H tp keep c.mem c.rsp 2208 above)
    (layout : StdioLayout E tp c.rsp 2208 above)
    (fs : word c.args 53 = tp) (owned : (Fread.fp c,allocationBytes) ∈ H.allocs)
    (post : Fread.Timer.regularSpec.post c o rs) (regs : HeaderRegs o.values w) (pc : Ptr) :
    ExitMemoryFrame c.mem (memStore o.store (slot w) pc) := by
  apply (it.exitMemory heap layout fs owned post).trans
  apply ExitMemoryFrame.stack (it.room.window.injective.of_space (it.returnedState post).view)
    (KeptBytes.store ..)
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  obtain ⟨eq,wr⟩ := it.returnSlot post regs
  change 0x4180ac ≤ (slot w).toNat ∧ (slot w).toNat+8 ≤ Memory.userLimit
  rw [eq]
  have floor := layout.stackBase
  have low := it.room.window.low
  have hi := it.locals.1
  constructor <;> omega

theorem ExitMemoryFrame.readerWindows {m k} (frame : ExitMemoryFrame m k)
    (input : FileRep m stdin .stdin) (output : FileRep m stdout .stdout)
    (windows : ReaderStaticWindows m) : ReaderStaticWindows k := by
  have source (p : Ptr) (kind) (rep : FileRep m p kind) (off : Nat) (fit : off+8≤232)
      (member : (p+BitVec.ofNat 64 off,64)∈exitWords) : field k p off 64=field m p off 64 := by
    have rd := rep.readable.sub (b:=p+BitVec.ofNat 64 off) (k:=8)
    apply frame.words _ _ member
    apply rd <;> rw [toNat_add_ofNat rep.readable.1 (by omega : off<232)]
    · omega
    · change p.toNat+off+8≤p.toNat+232; omega
  exact ⟨(source _ _ input 8 (by decide) (by decide)).trans
      (windows.input.trans (source _ _ input 16 (by decide) (by decide)).symm),
    (source _ _ output 40 (by decide) (by decide)).trans
      (windows.output.trans (source _ _ output 56 (by decide) (by decide)).symm)⟩

open ProvableZdr.Llama2c.Composition.CallLegs in
theorem ExitMemoryFrame.shutdownReads {m k tid} (frame : ExitMemoryFrame m k)
    (reads : ExitReads m) (word : memLoad m 0x4180a8 32 = tid) :
    ExitReads k ∧ memLoad k 0x4180a8 32 = tid := by
  refine ⟨⟨⟨frame.read _ 64 (by decide) reads.fini.1,
    (frame.words _ 64 (by decide) reads.fini.1).trans reads.fini.2⟩,
    ⟨frame.read _ 64 (by decide) reads.weak.1,
    (frame.words _ 64 (by decide) reads.weak.1).trans reads.weak.2⟩,
    ⟨frame.read _ 32 (by decide) reads.lock.1,
    (frame.words _ 32 (by decide) reads.lock.1).trans reads.lock.2⟩,
    frame.read _ 32 (by decide) reads.tid,frame.flag reads.flag⟩,
    (frame.words _ 32 (by decide) reads.tid).trans word⟩

end ProvableZdr.Llama2c.ReadCheckpoint
