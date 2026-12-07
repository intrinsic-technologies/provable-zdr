import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MapMemory
import ProvableZdr.Mallocng.Contracts
import LinuxUserProofs.Memory.Regions

namespace ProvableZdr.Llama2c.Basic
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- The page table used by the lifted null-pointer fault sites. -/
def PageZeroUnmapped (m : KernelData) : Prop := (Memory.space m).mapping? 0 = none

theorem PageZeroUnmapped.ofUnmapped {m : KernelData} (u : (Memory.space m).Unmapped 0 1) :
    PageZeroUnmapped m := by
  have e := LinuxUserProofs.Memory.Regions.unmapped_mapping_none _ _ u
  rwa [LinuxUserProofs.Memory.Regions.get?_mappings] at e

theorem PageZeroUnmapped.atOffset {m : KernelData} (h : PageZeroUnmapped m) {off : Nat}
    (low : off < BackingStore.pageSize) : (Memory.space m).mappingAt? off = none := by
  rwa [AddressSpace.mappingAt?, Nat.div_eq_of_lt low]

theorem PageZeroUnmapped.atTask {m : KernelData} {t : Task} (h : PageZeroUnmapped m)
    (current : m.currentTask? = some t) {off : Nat} (low : off < BackingStore.pageSize) :
    m.mappingAt? t.space off = none := by
  have e := h.atOffset low
  cases selected : m.space? t.space with
  | none => simp [KernelData.mappingAt?,selected]
  | some sp =>
    have space : Memory.space m=sp := by simp [Memory.space,KernelData.currentSpace?,current,selected]
    simpa only [KernelData.mappingAt?,selected,Option.bind_some] using space ▸ e

theorem PageZeroUnmapped.ofSpace {m k : KernelData} (h : PageZeroUnmapped m)
    (eq : Memory.space k = Memory.space m) : PageZeroUnmapped k := by
  unfold PageZeroUnmapped; rw [eq]; exact h

theorem PageZeroUnmapped.kept {m k ws} (h : PageZeroUnmapped m) (fr : KeptBytes m k ws) : PageZeroUnmapped k :=
  h.ofSpace fr.space

/-- R13 keeps the mapping on page zero across malloc, calloc and free. -/
theorem PageZeroUnmapped.afterHeap {c o H' depth request} (h : PageZeroUnmapped c.call.mem)
    (post : HeapPost c o H' depth request) (entry : HeapWF c.E c.H) : PageZeroUnmapped o.store :=
  (post.mappingAt_pageZero entry (by decide : 0 < BackingStore.pageSize)).trans
    (h.atOffset (by decide : 0 < BackingStore.pageSize))

/-- A successful release mmap starts above the mapped ELF text. Its frame
therefore preserves the page used by the unchecked buffer accesses. -/
theorem PageZeroUnmapped.afterCheckpoint {m k : KernelData} {base : BitVec 64} (h : PageZeroUnmapped m)
    (place : ReadCheckpoint.Mmap.Placement (Memory.space m) base) (text : (Memory.space m).mappingAt? 0x400000 ≠ none)
    (frame : Space.Frame m k (ReadCheckpoint.Mmap.outside base)) : PageZeroUnmapped k := by
  have hi := place.aboveText text
  have out : ReadCheckpoint.Mmap.outside base 0 := Or.inl (by change 0 < base.toNat/4096; omega)
  exact (frame.mappings 0 out).trans (h.atOffset (by decide : 0 < BackingStore.pageSize))

end ProvableZdr.Llama2c.Basic
