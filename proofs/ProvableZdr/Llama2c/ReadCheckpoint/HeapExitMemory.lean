import ProvableZdr.Llama2c.ReadCheckpoint.SlotGeometry
import ProvableZdr.Llama2c.ReadCheckpoint.ExitResources
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng

/-- Malloc/free may change heap mappings or bytes. The shutdown words lie
    in the allocator's foreign data segment, outside its context, errno and stack. -/
theorem ExitMemoryFrame.heap {c : HeapCall} {o H depth request m rsp below above}
    (old : HeapInv c.E m c.H) (post : HeapPost c o H depth request)
    (geom : StdioLayout c.E c.tp rsp below above) (floor : 0x4180ac≤(scratchBase c depth).toNat) :
    ExitMemoryFrame c.call.mem o.store := by
  have foreign {p : Ptr} {n : Nat} (lo : 0x416fa0≤p.toNat) (hi : p.toNat+n≤0x4180ac) :
      FileHeap.Foreign c.E p n := ⟨_,geom.dataSeg,lo,Nat.le_trans hi (by decide)⟩
  have wr {p : Ptr} {n : Nat} (lo : 0x416fa0≤p.toNat) (hi : p.toNat+n≤0x4180ac)
      (h : Writable code c.call.mem p n) : Writable code o.store p n := by
    rw [←geom.codeEq] at h ⊢
    exact FileHeap.foreignWritable old post (foreign lo hi) h geom.instructions
  refine ⟨fun p n mem => FileHeap.foreignReadable old post (foreign (exitWordBounds _ mem).1 (exitWordBounds _ mem).2),
    wr (by decide) (by decide),FileHeap.foreignReadable old post (foreign (by decide) (by decide)),wr (by decide) (by decide),?_⟩
  intro p n mem rd
  have hi : p.toNat+n/8≤0x4180ac := (exitWordBounds _ mem).2
  have gapAll : ∀ r∈exitWords, NumDisjoint (r.1,r.2/8) (ctxAddr,ctxSize) := by unfold exitWords NumDisjoint; decide +kernel
  have gap := gapAll _ mem
  have f := foreign (exitWordBounds _ mem).1 hi
  apply memLoad_congr
  intro i limit
  have addr := toNat_add_ofNat rd.1 limit
  apply post.frame.bytes
  · rw [addr]; have := rd.1; omega
  · rw [addr]; exact FileHeap.offHeap old post f i limit
  · intro w member
    simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · change ¬ (ctxAddr.toNat≤_ ∧ _<ctxAddr.toNat+ctxSize)
      rw [addr]; change p.toNat+n/8≤ctxAddr.toNat ∨ ctxAddr.toNat+ctxSize≤p.toNat at gap; omega
    · change ¬ ((errnoAddr c.tp).toNat≤_ ∧ _<(errnoAddr c.tp).toNat+4)
      rw [addr,geom.tpEq]; change ¬ (0x4180ac≤p.toNat+i ∧ p.toNat+i<0x4180ac+4); omega
    · change ¬ ((scratchBase c depth).toNat≤_ ∧ _<(scratchBase c depth).toNat+depth)
      rw [addr]; omega

end ProvableZdr.Llama2c.ReadCheckpoint
