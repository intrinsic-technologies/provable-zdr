import ProvableZdr.Mallocng.AllocSlot.MappedRegion

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective)
open ProvableZdr.Llama2c.Basic.Space (Outside RegionsOk)

/-- Only the current address space changes on a classed or direct anonymous
group mapping. Its data page count increases by at most the requested count. -/
theorem groupMap_view {m : KernelData} {t : Task} {sp : AddressSpace} (sys : HeapSys m) (inj : AllInjective m)
    (cur : m.currentTask?=some t) (found : m.space? t.space=some sp) (start pages : Nat) :
    let z := m.mapFreshPages t.space start pages ⟨true,true,false⟩
    HeapSys z ∧ AllInjective z ∧ CallMem m z (fun x => ¬Outside start pages x) [] ∧
      spaceDataPages (Memory.space z)≤spaceDataPages (Memory.space m)+pages ∧
      (Memory.space z).programBreak=(Memory.space m).programBreak := by
  intro z
  let perm : AddressSpace.Permissions := ⟨true,true,false⟩
  have curSpace : m.currentSpace?=some sp := by simp only [KernelData.currentSpace?,cur,Option.bind_some,found]
  have old : Memory.space m=sp := by simp only [Memory.space,curSpace,Option.getD_some]
  obtain ⟨orig,eq,ok⟩ := sys.space
  rw [curSpace] at eq
  obtain rfl := Option.some.inj eq
  have view := ProvableZdr.Llama2c.Basic.Space.fresh_space_eq cur found start pages perm
  obtain ⟨cs,_,_,_⟩ := Musl.InitTls.mapFresh_current cur found start pages perm
  have valid := And.intro
    (LinuxUserProofs.Memory.Regions.mapPages_regions_positive sp start m.backing.nextPage pages perm .privateAnonymous ok.1 ok.2)
    (LinuxUserProofs.Memory.Regions.mapPages_regions_ordered sp start m.backing.nextPage pages perm .privateAnonymous ok.1 ok.2)
  have ready : Musl.CallsReady z := ⟨sys.ready.quiet,⟨sys.ready.kvm.files,sys.ready.kvm.vms⟩,sys.ready.noHandler⟩
  have fr := ProvableZdr.Llama2c.Basic.Space.fresh cur found ok start pages perm
  have bound := ProvableZdr.Llama2c.Basic.Space.Budget.wp_mapPages_le sp start m.backing.nextPage pages perm .privateAnonymous false
  change spaceDataPages _ ≤ spaceDataPages sp + pages at bound
  refine ⟨⟨ready,⟨_,cs,valid⟩,ProvableZdr.Llama2c.Basic.Space.fresh_allocated cur found ok start pages perm sys.allocated,
      ProvableZdr.Llama2c.Basic.Space.fresh_filesApart cur found ok start pages perm sys.allocated sys.files,sys.process⟩,
    ProvableZdr.Llama2c.Basic.Space.fresh_allInjective cur found ok start pages perm sys.allocated inj,
    CallMem.of_frame (fr.restrict (fun _ h => Classical.not_not.mp h)) sys.allocated
      ((KernelKept.refl_of_space ⟨sp,curSpace⟩).mapFreshPages cur found ok start pages perm) [],?_,?_⟩
  · rw [show Memory.space z=_ from view,old]; exact bound
  · rw [show Memory.space z=_ from view,old]; exact AM.mapPages_programBreak _ _ _ _ _ _ _

end ProvableZdr.Mallocng.AllocSlot
