import ProvableZdr.Llama2c.ReadCheckpoint.LiveFile
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Inv

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

namespace FileLive
variable {q H ptr rsp fs size m} (h : FileLive q H ptr rsp fs size m)
include h

/-- The reader's four-byte GS store misses mallocng metadata, the thread
self-pointer, all stdio globals and every live FILE header. -/
theorem groupStore (value : BitVec 32) : FileLive q H ptr rsp fs size (memStore m (0x417324 : Ptr) value) := by
  let gs : Range := (0x417324,4)
  have foreign : FileHeap.Foreign q.E gs.1 gs.2 := ⟨_,h.layout.dataSeg,by decide,by decide⟩
  have safe : HeapSafe H q.tp gs := by
    have off : OffHeapRange H gs := by
      refine ⟨by decide,?_,by unfold NumDisjoint; decide,by unfold NumDisjoint; decide +kernel⟩
      intro r hr
      exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
        (by unfold Within; decide : Within gs ((0x416fa0 : Ptr),0x1220)) (h.heap.inv.1.regionsForeign r hr _ h.layout.dataSeg)
    exact ⟨off.low,fun f hf => fieldApart h.heap.inv.1.layout off hf,by rw [h.layout.tpEq]; unfold NumDisjoint; decide⟩
  have kept := KeptBytes.store m (0x417324 : Ptr) value
  have apart : StackApart m [⟨ptr,.checkpoint⟩] [gs] := by
    have inj := h.heap.window.injective
    have static_ : ∀ p∈[stdin,stdout,stderr], p.toNat+Musl.Stdio.fileBytes≤Memory.userLimit ∧
        NumDisjoint (p,Musl.Stdio.fileBytes) gs := by
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl <;> unfold NumDisjoint <;> decide
    have cells : ∀ r∈Refill.globalWords, r.1.toNat+r.2/8≤Memory.userLimit ∧
        NumDisjoint (r.1,r.2/8) gs := by
      intro r hr
      simp only [Refill.globalWords,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold NumDisjoint <;> decide
    refine ⟨fun r hr x hx => List.mem_singleton.mp hx ▸ inj.apart (cells r hr).1 safe.1 (cells r hr).2,?_⟩
    intro p who x hx
    obtain rfl := List.mem_singleton.mp hx
    rcases who with rfl|rfl|rfl|⟨f,hf,rfl⟩
    · exact inj.apart (static_ _ (by decide)).1 safe.1 (static_ _ (by decide)).2
    · exact inj.apart (static_ _ (by decide)).1 safe.1 (static_ _ (by decide)).2
    · exact inj.apart (static_ _ (by decide)).1 safe.1 (static_ _ (by decide)).2
    · obtain rfl := List.mem_singleton.mp hf
      have file := (h.stdio.heapFiles ⟨ptr,.checkpoint⟩ (List.mem_singleton_self _)).2.2.1
      exact inj.apart file.readable.1 safe.1 (StdioLayout.fileApart h.heap.inv h.owned foreign).symm
  exact {h with
    sizeWrite := kept.writable h.sizeWrite
    returnWrite := kept.writable h.returnWrite
    heap := h.heap.keptSafe (initOfAlloc h.heap.inv h.owned) kept (fun _ hx => List.mem_singleton.mp hx ▸ safe)
    stdio := h.stdio.afterStack kept apart
    current := (currentOfKept kept).trans h.current}

theorem slots {c : Call} (stack : c.rsp=rsp) :
    StackApart m [⟨ptr,.checkpoint⟩] (Fseek.stackWrites c) := by
  apply h.stackApart
  intro r hr
  have within_ (i : Fflush.Slot) : Within (StackWords.slot c i,8) (windowRange rsp 2208 q.above) := by
    have hi : i.val<5 := i.isLt
    have num : 8*i.val≤2208 := by omega
    apply HeapHere.within h.heap.window
    exact ⟨8*i.val,num,by dsimp; have := h.top; omega,by unfold StackWords.slot; rw [stack]⟩
  simp only [Fseek.stackWrites,Fseek.seekSlot,StackWords.ranges,Fflush.spills,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> exact within_ _

end FileLive
end ProvableZdr.Llama2c.ReadCheckpoint
