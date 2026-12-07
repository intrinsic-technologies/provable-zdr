import ProvableZdr.Mallocng.AllocSlot.GroupMapHeap
import ProvableZdr.Mallocng.AllocSlot.MappedZero

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open LinuxUser.Syscalls.Memory
open ProvableZdr.Llama2c (AllInjective)

/-- Every raw group-mmap reply either preserves the input kernel and reports
an errno, or extends the complete heap invariant and supplies the zero
sentinels for every group which fits. This also applies to direct large mmap. -/
theorem groupMmap_heap_reply {E H m} {task : Task} {sp : AddressSpace} (len addr : BitVec 64)
    (inv : HeapInv E m H) (sys : HeapSys m) (inj : AllInjective m) (code : E.code=image.code)
    (codeM : ∀ x∈E.code,(Memory.space m).mappingAt? x.1.toNat≠none)
    (cur : m.currentTask?=some task) (found : m.space? task.space=some sp)
    (choice : Mmap.Choice sp m.placementFloor (groupMmapArgs len) (.ofAnonymous (groupMmapArgs len))) :
    let e := Mmap.effect m task.space sp (groupMmapArgs len) choice
    let pages := Range.pageCount len
    let H' := {H with regions:=H.regions++[groupRegion e.value addr pages]}
    (e.kernel=m ∧ Musl.ErrorResult e.value) ∨
      (GroupPlacement m e.value pages ∧ HeapInv E e.kernel H' ∧ HeapSys e.kernel ∧ AllInjective e.kernel ∧
       H'.dataPages=H.dataPages+pages ∧ (∀ g : Meta,g.group=e.value → 16+g.stride*(g.lastIdx+1)≤pages*4096 →
       ∀ i,i≤g.lastIdx+1 → Field.Holds e.kernel ⟨g.slotStart i-4,1,0⟩)) := by
  intro e pages H'
  rcases groupMmap_effect m task.space sp len choice with err|⟨b,value,al,floor,pos,ceil,un,eff⟩
  · exact .inl err
  change e.value=BitVec.ofNat 64 b at value
  change e.kernel=m.mapFreshPages task.space (b/4096) pages ⟨true,true,false⟩ at eff
  change 0<pages*4096 at pos
  change b+pages*4096≤AddressSpace.userAddressLimit at ceil
  have small : b<2^64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) ceil) (by decide)
  have natValue : e.value.toNat=b := by rw [value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have first : m.currentSpace?=some sp := by simp only [KernelData.currentSpace?,cur,Option.bind_some,found]
  have old : Memory.space m=sp := by simp only [Memory.space,first,Option.getD_some]
  have place : GroupPlacement m e.value pages :=
    ⟨natValue ▸ al,natValue ▸ floor,by omega,natValue ▸ ceil,by rw [old,natValue]; exact un⟩
  have effect : e.kernel=m.mapFreshPages task.space (e.value.toNat/4096) pages ⟨true,true,false⟩ := by rw [natValue]; exact eff
  obtain ⟨heap,sys',inj',charge⟩ := groupMap_heap inv place addr code codeM sys inj cur found
  obtain ⟨_,v,ok⟩ := sys.space
  rw [first] at v
  obtain rfl := Option.some.inj v
  refine .inr ⟨place,effect ▸ heap,effect ▸ sys',effect ▸ inj',charge,?_⟩
  intro g group fits i idx
  rw [effect,←group]
  exact mapped_zero_boundaries cur found ok pages (group ▸ place.aligned)
    (group ▸ Nat.le_trans place.ceiling (by decide)) fits idx

end ProvableZdr.Mallocng.AllocSlot
