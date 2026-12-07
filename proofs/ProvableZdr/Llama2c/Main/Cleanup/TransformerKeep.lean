import ProvableZdr.Llama2c.Main.Cleanup.TransformerMapping
import ProvableZdr.Llama2c.Main.Cleanup.TransformerClose
import ProvableZdr.Llama2c.Calls.HeapApart

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls

set_option maxRecDepth 8192

private theorem stackForeign {l s base r} (res : Resources l s base)
    (part : InWindow (base+968) 32712 56 r) : FileHeap.Foreign (heapEnv l) r.1 r.2 := by
  obtain ⟨a,member,lo,hi⟩ := res.foreignStack
  have within_ := HeapHere.within res.window part
  exact ⟨a,member,Nat.le_trans lo within_.1,Nat.le_trans within_.2 hi⟩

/-- All footer, main-object and static ranges retained after the checkpoint
    unmap belong to one of the original launch ranges. -/
theorem keptForeign {l s base r} (res : Resources l s base)
    (member : r∈protectedRanges base false (mainKeep base)) :
    FileHeap.Foreign (heapEnv l) (keepRange r).1 (keepRange r).2 := by
  rcases List.mem_append.mp member with saved_|main
  · have both : r=(base-16,8) ∨ r=(base-8,8) := by simpa [saved] using saved_
    rcases both with rfl|rfl
    · exact stackForeign (r:=(base-16,8)) res ⟨984,by decide,by change 8≤984+56; decide,by change base-16=base+968-984; bv_omega⟩
    · exact stackForeign (r:=(base-8,8)) res ⟨976,by decide,by change 8≤976+56; decide,by change base-8=base+968-976; bv_omega⟩
  · rcases List.mem_cons.mp main with rfl|fixed
    · exact stackForeign (r:=(base,976)) res ⟨968,by decide,by change 976≤968+56; decide,by change base=base+968-968; bv_omega⟩
    · have ranges : ∀ t∈staticKeep, Within (keepRange t) (0x416fa0,0x1220) ∨ Within (keepRange t) (0x418060,0x150) := by
        unfold Within; decide +kernel
      rcases ranges r fixed with data|tls
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),data⟩
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),tls⟩

theorem mappingApart {l s base r H m p} (res : Resources l s base) (model : MappedModel l H m p)
    (member : r∈protectedRanges base false (mainKeep base)) : NumDisjoint (p,mappingLength) (keepRange r) := by
  obtain ⟨a,ha,sub⟩ := keptForeign res member
  exact Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (model.2.2.1 a ha)

theorem wrapperStack {l s base} (res : Resources l s base) (r)
    (mem : r∈protectedRanges base false (mainKeep base)) : NumDisjoint r (base-88,64) := by
  have full := scratchProtected res.window false (scratchMain res false) r mem
  have left := res.window.at_ (k:=992+freeScratch) (by decide)
  have right : (base+968-1056).toNat=(base+968).toNat-1056 := res.window.at_ (k:=1056) (by decide)
  have delta : base-88=base+968-1056 := by bv_omega
  apply Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ _ full
  change (base+968-BitVec.ofNat 64 (992+freeScratch)).toNat≤(base-88).toNat ∧
    (base-88).toNat+64≤(base+968-BitVec.ofNat 64 (992+freeScratch)).toNat+freeScratch
  rw [delta,left,right]
  have := res.window.low
  unfold freeScratch
  omega

/-- Both answers to __munmap preserve every main, TLS, stdio and footer
    byte needed by fd 3 close and the following sixteen run-state releases. -/
theorem mappingBytes {l s base H J m p keep} {d : Call} {o} (res : Resources l s base)
    (model : MappedModel l H m p) (effect : CheckpointEffect d p o)
    (heap : HeapHere (heapEnv l) J 0x418078 keep d.mem (base+968) 32712 56)
    (subset : ∀ r∈protectedRanges base false (mainKeep base), r∈keep)
    (sp : d.rsp=base-24) (fs : word d.args 53=0x418078) :
    BytesKept d.mem o.store (protectedRanges base false (mainKeep base)) := by
  intro r mem i hi
  have limit := (heap.keepMapped r (subset r mem)).1
  have lo : r.1.toNat+r.2≤Memory.userLimit := by omega
  have addr := toNat_add_ofNat lo hi
  apply effect.memory.bytes _ (by rw [addr]; omega)
  · rw [addr]
    intro bad
    apply bad
    apply (checkpointInterval model.1 _).mpr
    have sep := mappingApart res model mem
    change p.toNat+mappingLength≤r.1.toNat ∨ r.1.toNat+max 1 r.2≤p.toNat at sep
    change ¬(p.toNat≤r.1.toNat+i ∧ r.1.toNat+i<p.toNat+mappingLength)
    omega
  · rw [addr]
    apply Mallocng.Free.out_byte (a:=r) _ i hi
    intro w hw
    rw [unmapWrites heap sp fs] at hw
    rcases List.mem_cons.mp hw with rfl|last
    · exact wrapperStack res r mem
    · obtain rfl := List.mem_singleton.mp last
      exact (heap.keepOff r (subset r mem)).2.2

/-- No live allocation is part of the file mapping or either of the
    wrapper writes. This includes allocations retained by a failed free. -/
theorem mappingAllocations {l s base H J m p keep} {d : Call} {o} (res : Resources l s base)
    (model : MappedModel l H m p) (effect : CheckpointEffect d p o)
    (heap : HeapHere (heapEnv l) J 0x418078 keep d.mem (base+968) 32712 56)
    (mapped : (p,mappingLength)∈keep) (sp : d.rsp=base-24) (fs : word d.args 53=0x418078) :
    BytesKept d.mem o.store J.allocs := by
  intro r hr i hi
  obtain ⟨area,member,_,lower,upper⟩ := heap.inv.1.allocsGroup r hr
  have prior := (heap.keepOff _ mapped).1 _ member
  change NumDisjoint (p,mappingLength) area.range at prior
  have sep := Mallocng.NumDisjoint.within (Llama2c.RunState.ByteFrame.withinSelf _) (show Within r area.range from ⟨lower,upper⟩) prior
  have limit := (FileHeap.allocationAccess heap.inv hr).1.1
  have addr := toNat_add_ofNat limit hi
  apply effect.memory.bytes _ (by rw [addr]; omega)
  · rw [addr]
    intro bad
    apply bad
    apply (checkpointInterval model.1 _).mpr
    change p.toNat+mappingLength≤r.1.toNat ∨ r.1.toNat+r.2≤p.toNat at sep
    change ¬(p.toNat≤r.1.toNat+i ∧ r.1.toNat+i<p.toNat+mappingLength)
    omega
  · rw [addr]
    apply Mallocng.Free.out_byte (a:=r) _ i hi
    intro w hw
    rw [unmapWrites heap sp fs] at hw
    rcases List.mem_cons.mp hw with rfl|last
    · rw [show base-88=base+968-BitVec.ofNat 64 1056 by bv_omega]
      exact alloc_foreign heap.inv hr (heap.window.foreignAt res.foreignStack (k:=1056) (n:=64) (by decide) (by decide))
    · obtain rfl := List.mem_singleton.mp last
      exact alloc_foreign heap.inv hr ⟨(0x418060,0x150),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
        by decide,by decide⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
