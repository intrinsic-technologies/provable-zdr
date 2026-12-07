import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio
import ProvableZdr.Llama2c.Main.Cleanup.TransformerKeep

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

theorem imageTop : ∀ r∈releaseImageRanges, r.1.toNat+r.2≤0x416fe0 := by decide +kernel

private theorem memberForeign {l : Launch} (r) (hr : r∈releaseImageRanges) :
    Musl.Stdio.FileHeap.Foreign (heapEnv l) r.1 r.2 := by
  rcases List.mem_cons.mp hr with rfl|one
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),by decide,by decide⟩
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),by decide,by decide⟩

theorem imageBelowStack {l s base w} (res : Resources l s base)
    (inWindow : InWindow (base+968) 32712 56 w) (r) (mem : r∈releaseImageRanges) : NumDisjoint r w := by
  have pos := (HeapHere.within res.window inWindow).1
  change ((base+968)-BitVec.ofNat 64 32712).toNat≤w.1.toNat at pos
  rw [res.window.base] at pos
  have floor := res.stackBase
  exact .inl (Nat.le_trans (imageTop r mem) (by omega))

theorem imageFloor {l s base} (res : Resources l s base) {d : Call} {j : Nat} (small : j≤992)
    (sp : d.rsp=base+968-BitVec.ofNat 64 j) {E H tp keep} :
    0x416fe0≤(scratchBase ⟨d,E,H,tp,keep⟩ freeScratch).toNat := by
  let n := j+freeScratch
  have room : n≤32712 := by dsimp only [n,freeScratch]; omega
  have same : scratchBase ⟨d,E,H,tp,keep⟩ freeScratch=base+968-BitVec.ofNat 64 n := by
    unfold scratchBase; change d.rsp-BitVec.ofNat 64 freeScratch=_; rw [sp]; simp only [n,BitVec.ofNat_add,BitVec.sub_sub]
  rw [same,res.window.at_ room]
  have := res.stackBase; omega

theorem mappingImage {l s base H J m p keep} {d : Call} {o} (res : Resources l s base)
    (model : MappedModel l H m p) (effect : CheckpointEffect d p o)
    (heap : HeapHere (heapEnv l) J 0x418078 keep d.mem (base+968) 32712 56)
    (sp : d.rsp=base-24) (fs : word d.args 53=0x418078) : ReleaseImage d.mem o.store := by
  refine ⟨?_,effect.injective⟩
  intro r mem i hi
  have top := imageTop r mem
  have low := Nat.le_trans top (by decide : 0x416fe0≤Memory.userLimit)
  have addr := toNat_add_ofNat low hi
  apply effect.memory.bytes _ (by rw [addr]; omega)
  · rw [addr]; exact fun bad => bad (foreignCovered model (memberForeign r mem) i hi)
  · rw [addr]
    apply Mallocng.Free.out_byte (a:=r) _ i hi
    intro w hw
    rw [unmapWrites heap sp fs] at hw
    rcases List.mem_cons.mp hw with rfl|one
    · exact imageBelowStack res ⟨1056,by decide,by change 64≤1056+56; decide,by change base-88=base+968-1056; bv_omega⟩ r mem
    · obtain rfl := List.mem_singleton.mp one
      exact .inl (Nat.le_trans top (by decide))

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
