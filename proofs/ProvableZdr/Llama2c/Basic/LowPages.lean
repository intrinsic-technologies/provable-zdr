import ProvableZdr.Mallocng.Contracts
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.Memory.AddressSpace

/-! # Low pages that no stack can reach

Every present page up to and including the ELF header page 0x400 is a mapping that does not
grow down, and the header page is mapped. A fault at page zero then finds a first mapping above
it that does not grow down, so Linux grows no stack there, whatever the launch's
`mmap_min_addr`. The statement is B4's `BuildTokenizer.VectorNull.LowPages`. A heap call keeps it, because it introduces no mapping
that grows down (R36). -/

namespace ProvableZdr.Llama2c.Basic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- Every present page up to and including the ELF header is a non-stack mapping. -/
structure LowPages (sp : AddressSpace) : Prop where
  header : sp.mapping? 0x400≠none
  nonStack : ∀ page≤0x400, ∀ mp, sp.mapping? page=some mp → mp.growsDown=false

theorem LowPages.first {sp : AddressSpace} (h : LowPages sp) {f mp}
    (hit : sp.mappings.getEntryGT? 0=some (f,mp)) : mp.growsDown=false := by
  obtain ⟨mapped,_,least⟩ := (entryGT_iff _ _ _ _).mp hit
  cases head : sp.mapping? 0x400 with
  | none => exact (h.header head).elim
  | some header =>
    have atHeader := (LinuxUserProofs.Memory.getElem?_mappings sp 0x400).trans head
    exact h.nonStack f (least _ _ atHeader (by decide)) mp
      ((LinuxUserProofs.Memory.getElem?_mappings sp f).symm.trans mapped)

/-- No stack grows down to page zero. -/
theorem LowPages.outcome {k : KernelData} {sid : AddressSpaceId} {sp : AddressSpace} (h : LowPages sp)
    (found : k.space? sid=some sp) (limits : ResourceLimits) (start count : Nat) (perms : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) : StackGrowth.outcome k sid limits 0≠.grows start count perms kind := by
  unfold StackGrowth.outcome
  simp only [found,Nat.zero_div]
  split
  · simp
  · cases next : sp.mappings.getEntryGT? 0 with
    | none => simp
    | some pair =>
      obtain ⟨f,mp⟩ := pair
      simp [h.first next]

/-- A heap call introduces no mapping that grows down. -/
def HeapGrowth : Prop :=
  ∀ {c : HeapCall} {o : CFG.Output Value KernelData Reg.count} {H' : HeapState} {depth : Nat} {request : Option Nat},
    HeapPost c o H' depth request → ∀ {x : Nat} {mp : AddressSpace.Mapping},
      (Memory.space o.store).mappingAt? x=some mp → mp.growsDown=true →
      ∃ old, (Memory.space c.call.mem).mappingAt? x=some old ∧ old.growsDown=true

theorem heapGrowth : HeapGrowth := fun post => post.growsDown

theorem LowPages.afterHeap {c o H' depth request} (h : LowPages (Memory.space c.call.mem))
    (old : HeapWF c.E c.H) (post : HeapPost c o H' depth request) (header : ((0x400000:BitVec 64),0x190)∈c.E.foreign) :
    LowPages (Memory.space o.store) := by
  have away : OffHeap c.H H' 0x400000 := by
    intro r hr ⟨lo,hi⟩
    have separate := (List.mem_append.mp hr).elim (fun mem => old.regionsForeign r mem _ header)
      (fun mem => post.inv.1.regionsForeign r mem _ header)
    change r.base.toNat+r.len≤0x400000 ∨ 0x400000+0x190≤r.base.toNat at separate
    omega
  refine ⟨fun nil => h.header ((post.frame.mappings _ away).symm.trans nil),?_⟩
  intro page lo mp hit
  cases g : mp.growsDown with
  | false => rfl
  | true =>
    have hitAt : (Memory.space o.store).mappingAt? (page*4096)=some mp := by
      simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using hit
    obtain ⟨was,before,grew⟩ := heapGrowth post hitAt g
    have at_ : (Memory.space c.call.mem).mapping? page=some was := by
      simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using before
    have := h.nonStack page lo was at_
    rw [grew] at this; exact absurd this (by decide)

end ProvableZdr.Llama2c.Basic
