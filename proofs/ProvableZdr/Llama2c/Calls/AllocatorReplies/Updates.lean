import ProvableZdr.Llama2c.Calls.AllocatorReplies.Frame
import ProvableZdr.Mallocng.AllocMeta.Protect

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Memory.Regions

/-- Inductive inputs for the next raw memory call on this task's selected space. -/
structure SpaceFacts (ckpt : FileId) (k : KernelData) : Prop where
  regions : RegionFiles ckpt (Memory.space k)
  ordered : Basic.Space.RegionsOk (Memory.space k)
  allocated : Basic.Space.Allocated k

structure Update (ckpt : FileId) (k out : KernelData) : Prop extends MemoryReply ckpt k out where
  ordered : Basic.Space.RegionsOk (Memory.space out)

theorem Update.facts {ckpt k out} (h : Update ckpt k out) : SpaceFacts ckpt out :=
  ⟨h.regions,h.ordered,h.allocated⟩

theorem Update.refl {ckpt k} (facts : SpaceFacts ckpt k) : Update ckpt k k :=
  ⟨⟨facts.regions,fun _ mp h ex => ⟨mp,h,ex⟩,facts.allocated,rfl,fun _ _ _ _ => rfl⟩,facts.ordered⟩

theorem Update.trans {ckpt a b c} (ab : Update ckpt a b) (bc : Update ckpt b c) : Update ckpt a c := by
  refine ⟨⟨bc.regions,?_,bc.allocated,bc.files.1.trans ab.files.1,?_⟩,bc.ordered⟩
  · intro x mp hm hx
    obtain ⟨mid,hm,hx⟩ := bc.executable x mp hm hx
    exact ab.executable x mid hm hx
  · intro p hp i hi
    exact (bc.files.2 p (ab.files.1 ▸ hp) i hi).trans (ab.files.2 p hp i hi)

theorem RegionFiles.mapAnon {ckpt sp} (h : RegionFiles ckpt sp) (ok : Basic.Space.RegionsOk sp)
    (first top n : Nat) (perm : AddressSpace.Permissions) :
    RegionFiles ckpt (sp.mapPages first top n perm .privateAnonymous false) := by
  cases n with
  | zero => exact h
  | succ n =>
    intro addr r present
    have entry : (addr,r)∈(sp.mapPages first top (n+1) perm .privateAnonymous false).regions.toList :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr present
    change (addr,r)∈((sp.unmapPages first (n+1)).regions.insert first _).toList at entry
    rcases (insert_regions_member _ _ _ _).mp entry with new_|⟨_,old⟩
    · cases new_; intro pg found; contradiction
    · exact h.unmap ok _ _ _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp old)

section Selected
variable {ckpt : FileId} {k : KernelData} {task : Task} {sp : AddressSpace}
  (cur : k.currentTask?=some task) (found : k.space? task.space=some sp) (facts : SpaceFacts ckpt k)
include cur found facts

theorem splitUpdate (first n : Nat) : Update ckpt k (k.modifySpace task.space (·.splitRange first n)) := by
  have src : Memory.space k=sp := by simp [Memory.space,KernelData.currentSpace?,cur,found]
  have ok : Basic.Space.RegionsOk sp := src ▸ facts.ordered
  have h : RegionFiles ckpt sp := src ▸ facts.regions
  have fr := Basic.Space.splitRange cur found first n ok.2
  have dst := (Basic.Space.space_modify cur found (·.splitRange first n)).1
  refine ⟨⟨dst.symm ▸ h.splitRange first n,fun x m hm ex => ⟨m,(fr.mappings x trivial).symm.trans hm,ex⟩,
    ⟨facts.allocated.files,fun x p off hx => facts.allocated.mapped _ _ _ ((fr.location trivial).symm.trans hx)⟩,
    fr.tree,fun pg hp => fr.backing pg (facts.allocated.files pg hp)⟩,dst.symm ▸ ok.splitRange _ _⟩

theorem unmapUpdate (first n : Nat) : Update ckpt k (k.unmapPages task.space first n) := by
  have src : Memory.space k=sp := by simp [Memory.space,KernelData.currentSpace?,cur,found]
  have ok : Basic.Space.RegionsOk sp := src ▸ facts.ordered
  have h : RegionFiles ckpt sp := src ▸ facts.regions
  have fr := Basic.Space.unmap cur found ok first n
  have dst : Memory.space (k.unmapPages task.space first n)=sp.unmapPages first n :=
    (Basic.Space.space_modify cur found _).1
  have keep {x m} (hm : (Memory.space (k.unmapPages task.space first n)).mappingAt? x=some m) :
      (Memory.space k).mappingAt? x=some m := by
    by_cases outside : Basic.Space.Outside first n x
    · exact (fr.mappings x outside).symm.trans hm
    · unfold Basic.Space.Outside at outside
      rw [dst,mappingAt?_eq_mappings,unmapPages_mapping _ _ _ _ ok.1 ok.2,ite_eq_right outside] at hm; contradiction
  refine ⟨⟨dst.symm ▸ h.unmap ok first n,fun _ m hm ex => ⟨m,keep hm,ex⟩,
    ⟨facts.allocated.files,?_⟩,fr.tree,fun pg hp => fr.backing pg (facts.allocated.files pg hp)⟩,
    dst.symm ▸ And.intro (unmapPages_regions_positive sp first n ok.1 ok.2) (unmapPages_regions_ordered sp first n ok.1 ok.2)⟩
  intro x p off hl
  cases mapped : (Memory.space (k.unmapPages task.space first n)).mappingAt? x with
  | none => simp only [Memory.location,AddressSpace.resolve,mapped] at hl; contradiction
  | some m =>
    apply facts.allocated.mapped x p off
    simpa only [Memory.location,AddressSpace.resolve,mapped,keep mapped] using hl

theorem freshUpdate (first n : Nat) (perm : AddressSpace.Permissions) (nx : perm.execute=false) :
    Update ckpt k (k.mapFreshPages task.space first n perm) := by
  have src : Memory.space k=sp := by simp [Memory.space,KernelData.currentSpace?,cur,found]
  have ok : Basic.Space.RegionsOk sp := src ▸ facts.ordered
  have h : RegionFiles ckpt sp := src ▸ facts.regions
  have dst := Basic.Space.fresh_space_eq cur found first n perm
  have fr := Basic.Space.fresh cur found ok first n perm
  refine ⟨⟨dst.symm ▸ h.mapAnon ok _ _ _ _,?_,Basic.Space.fresh_allocated cur found ok first n perm facts.allocated,
    fr.tree,fun pg hp => fr.backing pg (facts.allocated.files pg hp)⟩,
    dst.symm ▸ And.intro (mapPages_regions_positive sp first _ n _ _ ok.1 ok.2)
      (mapPages_regions_ordered sp first _ n _ _ ok.1 ok.2)⟩
  intro x m hm exec
  by_cases outside : Basic.Space.Outside first n x
  · exact ⟨m,(fr.mappings x outside).symm.trans hm,exec⟩
  · rw [Basic.Space.fresh_mappingAt cur found ok first n perm outside] at hm
    cases Option.some.inj hm
    change perm.execute=true at exec
    rw [nx] at exec; contradiction

theorem breakUpdate (br : AddressSpace.ProgramBreak) :
    Update ckpt k (k.modifySpace task.space fun sp => {sp with programBreak:=br}) := by
  have src : Memory.space k=sp := by simp [Memory.space,KernelData.currentSpace?,cur,found]
  have dst := (Basic.Space.space_modify cur found (fun sp => {sp with programBreak:=br})).1
  have fr := Basic.Space.brkSet cur found br (fun _ => True)
  refine ⟨⟨?_,fun x m hm ex => ⟨m,(fr.mappings x trivial).symm.trans hm,ex⟩,
    ⟨facts.allocated.files,fun x p off hx => facts.allocated.mapped _ _ _ ((fr.location trivial).symm.trans hx)⟩,
    fr.tree,fun pg hp => fr.backing pg (facts.allocated.files pg hp)⟩,?_⟩
  · rw [dst]; exact src ▸ facts.regions
  · rw [dst]; exact src ▸ facts.ordered

end Selected
end ProvableZdr.Llama2c.Calls.AllocatorReplies
