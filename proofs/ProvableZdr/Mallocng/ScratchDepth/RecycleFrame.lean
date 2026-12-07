import ProvableZdr.Mallocng.Public.GroupResult
import ProvableZdr.Mallocng.ScratchDepth.SlotStores

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open Malloc.Public AllocSlot

/-- Recycling the pending metadata slot touches only its heap and the context. -/
theorem recycle_frame {c m H home addr z} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H home)
    (prior : HeapFrameW c.H (ownWrites c 720) c.call.mem m H)
    (issued : H.Issued addr) (store : z = recycleQueue (clearUnused m addr) H addr) :
    HeapFrameW c.H (ownWrites c 720) c.call.mem z (freeQueue H addr) := by
  apply slot_stores_frame (offset:=0) hp mem caller prior (store ▸ recycle_kept m H addr)
    (fun _ hw => .inr (recycle_heap_site (c:=c) mem.inv.1 issued hw))
  rw [freeQueue_eq]

end ProvableZdr.Mallocng.ScratchDepth
