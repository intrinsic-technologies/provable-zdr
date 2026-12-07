import ProvableZdr.Gate.Proof.CrossTaskRetryGrowth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenPath

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM

private abbrev afterGrow := (privconst% ProvableZdr.Gate.Proof.CrossTaskRetryGrowth ProvableZdr.Gate.Proof.PageStep.afterGrow)
private abbrev keptRegion := (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.keptRegion)

/-- On pages below an extension, mapping and merging the new region leaves
the same page entry and the same visible part of the original region. -/
private theorem mapping_below (sp : AddressSpace) (start back count page : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (nonzero : count ≠ 0) (below : page < start) :
    (afterGrow (sp.mapPages start back count permissions kind true) start count).mapping? page =
      sp.mapping? page := by
  let mapped := sp.mapPages start back count permissions kind true
  let grown := afterGrow mapped start count
  have pageEq : grown.pages[page]? = sp.pages[page]? := by
    have mp : mapped.pages[page]? = sp.pages[page]? := by
      dsimp only [mapped,AddressSpace.mapPages]
      rw [mapRegion_pages _ _ _ _ nonzero,ite_eq_right (by omega)]
    dsimp only [grown,afterGrow]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Gate.Proof.CrossTaskRetryGrowth `ProvableZdr.Gate.Proof.PageStep.afterGrow))))
    split <;> try dsimp only
    all_goals try split
    all_goals exact mp
  have regionEq (j : Nat) (lt : j < start) :
      grown.regions[j]? = (sp.regions[j]?).map (keptRegion start j) := by
    have mp := (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.mapPages_kept_region)
      sp start back count j permissions kind true nonzero (.inl lt)
    change (afterGrow mapped start count).regions[j]? = _
    dsimp only [afterGrow]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Gate.Proof.CrossTaskRetryGrowth `ProvableZdr.Gate.Proof.PageStep.afterGrow))))
    split <;> try dsimp only
    all_goals try split
    all_goals first | exact mp | skip
    simpa only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,
      ite_eq_right (by omega : ¬start = j),ite_eq_right (by omega : ¬start+count = j)] using mp
  change grown.mapping? page = _
  unfold AddressSpace.mapping? AddressSpace.region?
  simp only [Std.TreeMap.get?_eq_getElem?,pageEq]
  rcases (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_cases)
      sp.regions page with empty | ⟨f,r,atF,le,last⟩
  · have none := (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_none)
      grown.regions page (fun j bound => by rw [regionEq j (by omega),empty j bound]; rfl)
    rw [none,(privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_none) _ _ empty]
  · have old := getEntryLE?_of_max sp.regions atF le fun j t atJ bound =>
      Nat.le_of_not_gt (fun greater => by rw [last _ greater bound] at atJ; cases atJ)
    have lt : f < start := by omega
    have new := getEntryLE?_of_max grown.regions
      (show grown.regions[f]? = some (keptRegion start f r) by rw [regionEq f lt,atF]; rfl) le
      (fun j t atJ bound => Nat.le_of_not_gt (fun greater => by
        rw [regionEq j (by omega),last _ greater bound] at atJ; cases atJ))
    rw [old,new]
    have same : (page < f + min r.pageCount (start-f)) ↔ page < f+r.pageCount := by omega
    simp only [keptRegion] at *
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUserProofs.VM.StackGrowthMerge `LinuxUserProofs.VM.keptRegion))))
    simp only [lt,↓reduceIte,Option.filter_some,same]
    split <;> rfl

/-- The actual caller space after growth, along with every old lookup below
the new pages. The physical backing bound supplies the corresponding byte frame. -/
theorem open_growth_space {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    (vm : k.space? id = some sp) (start n : Nat) (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    ∃ grown, (StackGrowth.grow k id start n perm kind).space? id = some grown ∧
      ∀ a, a / BackingStore.pageSize < start → grown.mappingAt? a = sp.mappingAt? a := by
  by_cases zero : n = 0
  · subst n; exact ⟨sp,by simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using vm,fun _ _ => rfl⟩
  obtain ⟨grown, hit, _⟩ := stackGrowth_pages k id sp vm start n perm kind
  refine ⟨grown,hit,?_⟩
  have result : grown = afterGrow (sp.mapPages start k.backing.nextPage n perm kind true) start n := by
    change k.spaces[id]? = some sp at vm
    simp only [StackGrowth.grow,beq_iff_eq,zero,ite_false,KernelData.space?,KernelData.mapFreshPages,
      KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,KernelData.modifySpace,
      Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,vm,Option.map_some] at hit
    exact (Option.some.inj hit).symm
  intro a below
  rw [result]
  exact mapping_below sp start k.backing.nextPage n _ perm kind zero below

end ProvableZdr.Gate.Proof.Extra.ChildTrack
