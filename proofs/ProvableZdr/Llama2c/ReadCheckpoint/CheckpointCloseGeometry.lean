import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFcloseReady
import ProvableZdr.Llama2c.ReadCheckpoint.CloseSite
import ProvableZdr.Llama2c.Musl.Stdio.PipeInv

namespace ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng

/-- The concrete fread list and its two lock words suffice for the libc
    unlink. The allocator receives the same owned FILE at the subsequent free. -/
theorem closeGeometry {c : Call} {inode E H tp}
    (geo : StdioLayout E tp c.rsp 2208 488)
    (heap : HeapHere E H tp (closeKeep c.rsp 488) c.mem c.rsp 2208 488)
    (own : FileHeap.owns H c.mem (Fclose.fp c) allocationBytes)
    (file : FileRep c.mem (Fclose.fp c) .checkpoint) (fd : DescriptorIs c.mem 3 (.file inode))
    (list : Linked c.mem 0 (memLoad c.mem ListAdd.head 64) [⟨Fclose.fp c,.checkpoint⟩])
    (head : Readable c.mem ListAdd.head 8 ∧ Writable code c.mem ListAdd.head 8)
    (locks : Readable c.mem 0x417363 1 ∧ memLoad c.mem 0x417363 8 = 0)
    (lock : Readable c.mem 0x4177b8 4 ∧ memLoad c.mem 0x4177b8 32 = 0)
    (ret : c.Returnable) (read : Fflush.consumed c.mem (Fclose.fp c))
    (align : c.rsp.toNat % 16 = 8) (fs : word c.args 53 = tp) (df : c.args[22].get 1 = 0) :
    Fclose.Timer.Ready (checkpointFileContext c inode E H tp 488) := by
  change memLoad c.mem ListAdd.head 64 = Fclose.fp c ∧ field c.mem (Fclose.fp c) 104 64 = 0 ∧
    field c.mem (Fclose.fp c) 112 64 = 0 at list
  have limits : ∀ x ∈ listGlobals, dataBase ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ dataBase+dataLen := by decide +kernel
  apply fcloseReady (below:=2208) (above:=488) _ _ (checkpointCloseHeap geo heap own (by decide) align fs df) fd rfl rfl rfl
  · exact ⟨heap.window,by decide,by decide,file,geo.fileOut heap.inv own file heap.window,ret,read,.inl rfl⟩
  · exact ⟨list.2.1,list.2.2,head.1,head.2,list.1,locks.1,locks.2,lock.1,lock.2,
      fun x hx => geo.dataOut (limits x hx).2,fun x hx => StdioLayout.fileApart heap.inv own (dataForeign geo.data (limits x hx).1 (limits x hx).2)⟩

end ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
