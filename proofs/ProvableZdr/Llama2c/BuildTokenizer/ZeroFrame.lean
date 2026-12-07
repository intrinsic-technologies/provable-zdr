import ProvableZdr.Llama2c.BuildTokenizer.ZeroLaunch
import ProvableZdr.Llama2c.ReadCheckpoint.FreadTask
import ProvableZdr.Llama2c.Basic.Space.Success

namespace ProvableZdr.Llama2c.BuildTokenizer.VectorNull
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio
open LinuxUserProofs.Memory.Regions

theorem LowPages.afterCheckpoint {m k : KernelData} {base : Ptr} (h : LowPages (Memory.space m))
    (place : ReadCheckpoint.Mmap.Placement (Memory.space m) base) (frame : Basic.Space.Frame m k (ReadCheckpoint.Mmap.outside base)) :
    LowPages (Memory.space k) := by
  have hi := place.aboveText h.header
  have aligned := place.aligned
  have same (page : Nat) (lo : page≤0x400) : (Memory.space k).mapping? page=(Memory.space m).mapping? page := by
    have out : ReadCheckpoint.Mmap.outside base (page*4096) := .inl (by change page*4096/4096<base.toNat/4096; omega)
    simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using frame.mappings _ out
  exact ⟨fun nil => h.header ((same _ (by decide)).symm.trans nil),fun page lo mp hit =>
    h.nonStack page lo mp ((same _ lo).symm.trans hit)⟩

theorem LowPages.afterFread {c o log} (h : LowPages (Memory.space c.mem)) (one : ReadCheckpoint.SingleSpaceId c.mem)
    (timer : NoArmedTimer c.mem) (out : Musl.Stdio.Fread.Result c o log) : LowPages (Memory.space o.store) :=
  (ReadCheckpoint.FreadTask.result one timer out).space ▸ h

/-- HeapFrame already handles every off-heap address, including the ELF
    header. Only a mapping inside an old or new heap region needs the
    allocator's guarantee that it did not introduce a growing stack. -/
theorem LowPages.afterHeap {c o H' depth} (h : LowPages (Memory.space c.call.mem)) (old : HeapWF c.E c.H)
    (post : HeapPost c o H' depth) (header : ((0x400000:Ptr),0x190)∈c.E.foreign)
    (inside : ∀ page≤0x400, ¬OffHeap c.H H' (page*4096) → ∀ mp,
      (Memory.space o.store).mapping? page=some mp → mp.growsDown=false) :
    LowPages (Memory.space o.store) := by
  have away : OffHeap c.H H' 0x400000 := by
    intro r hr ⟨lo,hi⟩
    have separate := (List.mem_append.mp hr).elim (fun mem => old.regionsForeign r mem _ header)
      (fun mem => post.inv.1.regionsForeign r mem _ header)
    change r.base.toNat+r.len≤0x400000 ∨ 0x400000+0x190≤r.base.toNat at separate
    omega
  refine ⟨fun nil => h.header ((post.frame.mappings _ away).symm.trans nil),?_⟩
  intro page lo mp hit
  by_cases outside : OffHeap c.H H' (page*4096)
  · have eq : (Memory.space o.store).mapping? page=(Memory.space c.call.mem).mapping? page := by
      simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using post.frame.mappings _ outside
    exact h.nonStack page lo mp (eq.symm.trans hit)
  · exact inside page lo outside mp hit

/-- brk growth and anonymous mmap install non-growing regions. -/
theorem LowPages.mapPages {sp} (h : LowPages sp) (valid : Basic.Space.RegionsOk sp) (start backing count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    LowPages (sp.mapPages start backing count perms kind false) := by
  have at_ (page) := mapPages_mapping sp start backing count perms kind page valid.1 valid.2 false
  refine ⟨?_,?_⟩
  · intro nil
    rw [←get?_mappings,at_] at nil
    split at nil
    · contradiction
    · exact h.header ((get?_mappings ..).symm.trans nil)
  · intro page lo mp hit
    rw [←get?_mappings,at_] at hit
    split at hit
    · cases Option.some.inj hit; rfl
    · exact h.nonStack page lo mp ((get?_mappings ..).symm.trans hit)

theorem LowPages.unmapPages {sp} (h : LowPages sp) (valid : Basic.Space.RegionsOk sp) (start count : Nat)
    (header : 0x400<start ∨ start+count≤0x400) : LowPages (sp.unmapPages start count) := by
  have at_ (page) := unmapPages_mapping sp start count page valid.1 valid.2
  refine ⟨?_,?_⟩
  · intro nil; rw [←get?_mappings,at_,ite_eq_left header] at nil
    exact h.header ((get?_mappings ..).symm.trans nil)
  · intro page lo mp hit; rw [←get?_mappings,at_] at hit
    split at hit
    · exact h.nonStack page lo mp ((get?_mappings ..).symm.trans hit)
    · contradiction

theorem LowPages.protectPages {sp} (h : LowPages sp) (valid : Basic.Space.RegionsOk sp) (start count : Nat)
    (perms : AddressSpace.Permissions) : LowPages (sp.protectPages start count perms) := by
  have at_ (q) := (Basic.Space.Regions.protectPages sp start count perms valid.2 q).2
  refine ⟨?_,?_⟩
  · intro nil
    rcases at_ 0x400 with eq|eq
    · exact h.header (eq.symm.trans nil)
    · cases old : sp.mapping? 0x400 with
      | none => exact h.header old
      | some mp => rw [eq,old] at nil; contradiction
  · intro q low mp hit
    rcases at_ q with eq|eq
    · exact h.nonStack q low mp (eq.symm.trans hit)
    · cases old : sp.mapping? q with
      | none => rw [eq,old] at hit; contradiction
      | some before => rw [eq,old] at hit; cases Option.some.inj hit; exact h.nonStack q low before old

end ProvableZdr.Llama2c.BuildTokenizer.VectorNull
