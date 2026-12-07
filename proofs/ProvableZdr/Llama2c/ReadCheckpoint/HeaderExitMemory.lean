import ProvableZdr.Llama2c.ReadCheckpoint.ExitMemory

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng

/-- Stack frames above the program's data and TLS preserve all shutdown words. -/
theorem ExitMemoryFrame.stack {m k W} (inj : AllInjective m) (fr : KeptBytes m k W)
    (ranges : ∀ x∈W, 0x4180ac≤x.1.toNat ∧ x.1.toNat+x.2≤Memory.userLimit) :
    ExitMemoryFrame m k := by
  refine ⟨fun _ _ _ => fr.readable,fr.writable,fr.readable,fr.writable,?_⟩
  intro p bits member rd
  apply fr.load_disj inj rd.1
  intro x hx
  exact ⟨(ranges x hx).2,.inl (Nat.le_trans (exitWordBounds _ member).2 (ranges x hx).1)⟩

/-- Fread's scratch, destination, checkpoint FILE allocation and errno all
    miss the fini-array, lock, thread ID and the four static FILE cursors. -/
theorem CheckpointItem.exitMemory {c q H initial inode pages body pos o rs}
    (it : CheckpointItem c q.above initial inode pages body pos)
    (live : FileLive q H (Fread.fp c) c.rsp (word c.args 53) (word c.args 13) c.mem)
    (post : Fread.regularSpec.post c o rs) : ExitMemoryFrame c.mem o.store := by
  let win := it.room.window
  have same := (it.returnedState post).view
  have words := it.frameAtReturn live.heap live.fsEq live.owned post
  have errno : Musl.errnoSlotOf c.args c.mem=0x4180ac := by
    change memLoad c.mem (word c.args 53) 64+0x34=0x4180ac
    rw [live.fsEq,live.heap.errno.2.1,live.layout.tpEq]; decide
  refine ⟨fun _ _ _ => Musl.Stdio.Exit.readableOfSpace same,Musl.Stdio.Exit.writableOfSpace same,
    Musl.Stdio.Exit.readableOfSpace same,Musl.Stdio.Exit.writableOfSpace same,?_⟩
  intro p bits member rd
  have lo : 0x416fa0≤p.toNat := (exitWordBounds _ member).1
  have hi : p.toNat+bits/8≤0x4180ac := (exitWordBounds _ member).2
  have far : FileHeap.Foreign q.E p (bits/8) := ⟨_,live.layout.dataSeg,lo,Nat.le_trans hi (by decide)⟩
  have away := (alloc_foreign live.heap.inv live.owned far).symm
  have floor := live.layout.stackBase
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

end ProvableZdr.Llama2c.ReadCheckpoint
