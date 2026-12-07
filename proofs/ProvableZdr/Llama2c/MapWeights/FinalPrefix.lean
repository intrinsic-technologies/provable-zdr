import ProvableZdr.Llama2c.MapWeights.Prefix
import ProvableZdr.Llama2c.MapWeights.Satisfies
import ProvableZdr.Llama2c.Launch.StateSlot

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Concrete

/-- Use the heap selected by the final classifier return. The fd, mapping
    pointer and file length are all in the mapper's native byte frame. -/
theorem FinalAt.weightPrefix {p o J tok emb qd kd vd ad gd dd ud cd l ds H s}
    (r : Ready p)
    (fa : FinalAt p [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd] (FinalC p tok emb qd kd vd ad gd dd ud cd) o J)
    (slot : WeightsSlot l ds H (atPrefix l ds))
    (entry : p.outer.mem = (atPrefix l ds).external) (store : o.store = s.external)
    (env : p.env = heapEnv l)
    (transformer : word p.outer.args 6 = reg (atPrefix l ds) .rsp + 200)
    (object : word p.outer.args 7 = (reg (atPrefix l ds) .rsp + 120) + 80 + 32)
    (mapWord : memLoad p.outer.mem (word p.outer.args 6 + 272) 64 = p.map)
    (kept : (p.map,7160352768) ∈ keep p) :
    WeightPrefix l J s (reg (atPrefix l ds) .rsp + 120) := by
  obtain ⟨post,ptr,recorded,nonzero,obj⟩ := FinalAt.returnedWithObject r fa
  have coord : reg (atPrefix l ds) .rsp + 120 + 80 = word p.outer.args 6 := by rw [transformer]; bv_omega
  have frame (off bits : Nat) (range : Llama2c.Range) (mem : range ∈ keep p)
      (index : Nat) (address : word p.outer.args 6 + BitVec.ofNat 64 off = range.1 + BitVec.ofNat 64 index)
      (bound : index + (bits+7)/8 ≤ range.2) :
      memLoad o.store (word p.outer.args 6 + BitVec.ofNat 64 off) bits =
      memLoad p.outer.mem (word p.outer.args 6 + BitVec.ofNat 64 off) bits := by
    apply memLoad_congr
    intro i hi
    have equal := post.frame _ mem (index+i) (by omega)
    simpa only [address,BitVec.ofNat_add,BitVec.add_assoc] using equal
  have fd := frame 264 32 (word p.outer.args 6+264,4) (by simp [keep]) 0 (by simp) (by dsimp only; decide)
  have cell := frame 272 64 (word p.outer.args 6+272,16) (by simp [keep]) 0 (by simp) (by dsimp only; decide)
  have len := frame 280 64 (word p.outer.args 6+272,16) (by simp [keep]) 8 (by bv_omega) (by dsimp only; decide)
  rw [store,entry,transformer] at fd cell len
  rw [entry,transformer] at mapWord
  have provenance := slot.provenance
  dsimp only at provenance
  rw [mapWord] at provenance
  apply weightPrefixOfObject (map := p.map) ptr p.initial.allocs (object ▸ store ▸ obj)
    (env ▸ store ▸ fa.live.heap.inv) recorded nonzero
  · rw [coord,transformer]; exact fd.trans slot.fdWord
  · rw [coord,transformer]; exact len.trans slot.lengthWord
  · dsimp only
    have mapped : memLoad s.external (reg (atPrefix l ds) .rsp + 200 + 272) 64 = p.map := cell.trans mapWord
    rw [coord,transformer,mapped]
    exact ⟨provenance.1,provenance.2.1,provenance.2.2.1,
      (fa.live.heap.keepOff _ (List.mem_append_left _ kept)).1,store ▸ post.readable _ kept⟩

theorem FinalAt.weightsCompute {p o J tok emb qd kd vd ad gd dd ud cd l ds H} {s : KernelState}
    (r : Ready p)
    (fa : FinalAt p [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd] (FinalC p tok emb qd kd vd ad gd dd ud cd) o J)
    (slot : WeightsSlot l ds H (atPrefix l ds))
    (entry : p.outer.mem = (atPrefix l ds).external) (store : o.store = s.external)
    (transformer : word p.outer.args 6 = reg (atPrefix l ds) .rsp + 200)
    (object : word p.outer.args 7 = (reg (atPrefix l ds) .rsp + 120) + 80 + 32)
    (mapWord : memLoad p.outer.mem (word p.outer.args 6 + 272) 64 = p.map) :
    WeightsCompute J s.external (reg (atPrefix l ds) .rsp + 120) := by
  obtain ⟨post,ptr,recorded,nonzero,obj⟩ := FinalAt.returnedWithObject r fa
  have gsKeep : ((0x417324 : BitVec 64), 4) ∈ keep p := by simp [keep]
  have gsAfter : GsGlobal s.external :=
    GsGlobal.of_bytesKept (entry ▸ slot.gs) (store ▸ post.frame) gsKeep (store ▸ post.readable _ gsKeep)
  have cellKeep : (word p.outer.args 6 + 272, 16) ∈ keep p := by simp [keep]
  have cell : memLoad o.store (word p.outer.args 6 + 272) 64 =
      memLoad p.outer.mem (word p.outer.args 6 + 272) 64 := by
    have eq := Musl.Stdio.FileHeap.fieldKept post.frame cellKeep (off := 0) (bits := 64) (by decide)
    simpa [Musl.Stdio.field] using eq
  have modelEq : Llama2c.Main.Cleanup.modelBase s.external (reg (atPrefix l ds) .rsp + 120) = p.map := by
    unfold Llama2c.Main.Cleanup.modelBase
    have addr : reg (atPrefix l ds) .rsp + 120 + 80 + 272 = word p.outer.args 6 + 272 := by
      rw [transformer]; bv_omega
    rw [addr, ← store]
    exact cell.trans mapWord
  let grants := Allocation.all.map (fun a => (ptr a, a.bytes))
  have list : J.allocs = grants.reverse ++ p.initial.allocs := recorded
  have allMem (a : Allocation) : a ∈ Allocation.all := by
    cases a with
    | embedding => decide
    | descriptor f => cases f <;> decide
  refine ⟨gsAfter, ptr, fun a => ⟨nonzero a, ?_⟩, modelEq.symm ▸ (object ▸ store ▸ obj)⟩
  rw [list]
  exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨a, allMem a, rfl⟩))

end ProvableZdr.Llama2c.MapWeights
