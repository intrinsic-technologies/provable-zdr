import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.ErrnoLocation
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.LibcFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.LibcMallocImpl
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Lock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.MallocAllocMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.MallocAllzerop
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Mmap
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Mprotect
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Munmap
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.SyscallRet
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Unlock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.VmWait
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.AllocSlot
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Calloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Free
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.GetMeta
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Malloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Memcpy
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.Memset
import ProvableZdr.Mallocng.ScratchDepth.Interior.Symbols.NontrivialFree

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

/-- Every symbol in the common malloc/calloc/free closure is linked to its
    actual instruction, liveness and timer-locality certificates. -/
theorem allocatorRegistered : ∀ f ∈ allocatorNames, Registered f := by
  intro f member
  simp only [allocatorNames,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Symbols.ErrnoLocation.registered
  · exact Symbols.LibcFree.registered
  · exact Symbols.LibcMallocImpl.registered
  · exact Symbols.Lock.registered
  · exact Symbols.MallocAllocMeta.registered
  · exact Symbols.MallocAllzerop.registered
  · exact Symbols.Mmap.registered
  · exact Symbols.Mprotect.registered
  · exact Symbols.Munmap.registered
  · exact Symbols.SyscallRet.registered
  · exact Symbols.Unlock.registered
  · exact Symbols.VmWait.registered
  · exact Symbols.AllocSlot.registered
  · exact Symbols.Calloc.registered
  · exact Symbols.Free.registered
  · exact Symbols.GetMeta.registered
  · exact Symbols.Malloc.registered
  · exact Symbols.Memcpy.registered
  · exact Symbols.Memset.registered
  · exact Symbols.NontrivialFree.registered

noncomputable abbrev imageLayout := registeredLayout allocatorRegistered

theorem cursor_local {root t s} (atCursor : ThreadAt instrs root t s) (member : imageLayout.member t.fn) :
    ExpiryLocal code t.cursor.body := by
  obtain ⟨e,found,⟨body,block⟩,is,_,pos,bodyEq,_⟩ := atCursor
  have whole := (allocatorRegistered t.fn member).locality e found t.label body block
  rw [← ((instrs.fn t.fn e found).block _ _ block).block] at whole
  have localTail := residual_local whole t.index
  rw [pos] at localTail
  exact bodyEq.symm ▸ localTail

theorem cursor_local_for {layout : AllocatorLayout instrs} {root t s}
    (atCursor : ThreadAt instrs root t s) (member : layout.member t.fn)
    (reachable : layout.reach t.fn t.label := by exact trivial) :
    ExpiryLocal code t.cursor.body := by
  obtain ⟨e,found,⟨body,block⟩,is,_,pos,bodyEq,_⟩ := atCursor
  have whole := layout.locality t.fn e member found t.label reachable body block
  rw [← ((instrs.fn t.fn e found).block _ _ block).block] at whole
  have localTail := residual_local whole t.index
  rw [pos] at localTail
  exact bodyEq.symm ▸ localTail

end ProvableZdr.Mallocng.ScratchDepth.Interior
