import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Attempt
import ProvableZdr.Gate.Proof.Machine.PrefixDecisions

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- All gate regions are anonymous or ELF image mappings. This rules out a
past-end file page when reading a syscall buffer, including after stack growth. -/
def ParentRegions (k : KernelData) : Prop :=
  ∀ sp, k.space? ⟨0⟩ = some sp → ∀ key r, sp.regions.get? key = some r → ParentRegion r

private theorem growRegions {k id st n m} (old : ParentRegions k)
    (upper : k.mappingAt? id ((st+n)*BackingStore.pageSize) = some m) :
    ParentRegions (StackGrowth.grow k id st n m.permissions m.kind) := by
  intro dst got
  by_cases zero : n = 0
  · exact old dst (by simpa [StackGrowth.grow,zero] using got)
  change (StackGrowth.grow k id st n m.permissions m.kind).spaces[(⟨0⟩ : AddressSpaceId)]? = some dst at got
  simp only [StackGrowth.grow,beq_iff_eq,zero,↓reduceIte,KernelData.mapFreshPages,KernelData.modifySpace,
    Std.TreeMap.getElem?_modify] at got
  split at got
  · rename_i eq
    obtain rfl := Std.LawfulEqCmp.eq_of_compare eq
    rw [ite_eq_left eq] at got
    change ((k.spaces[_]?).map _).map _ = some dst at got
    obtain ⟨base, first, last⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨sp,found,rfl⟩ := Option.map_eq_some_iff.mp first
    change k.space? ⟨0⟩ = some sp at found
    simp only [KernelData.mappingAt?, found, Option.bind_some, AddressSpace.mappingAt?,
      Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] at upper
    unfold AddressSpace.mapping? at upper
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at upper
    obtain ⟨_, _, ⟨f,r⟩, owner, rfl⟩ := upper
    have source := LinuxUserProofs.Memory.Regions.region?_eq_some sp _ (f,r) owner
    have original := old sp found f r (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp source.1)
    have kind : (r.kind.advance (st+n-f) = .privateAnonymous ∨ r.kind.advance (st+n-f) = .elfImage) := by
      rcases original.1 with eq | eq <;> rw [eq] <;> first | exact .inl rfl | exact .inr rfl
    have mapped := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixDecisions
      ProvableZdr.Gate.Proof.parentRegion_mapRegion) st
      ({ pageCount := n, permissions := r.permissions, kind := r.kind.advance (st+n-f),
         growsDown := true } : AddressSpace.Region)
      (fun off => ({backing := some ((k.allocateZeroed n).1 + off)} : AddressSpace.Page))
      ⟨kind,rfl⟩ (old sp found)
    dsimp only at last
    split at last <;> try exact last ▸ mapped
    rename_i added prev addedKey endKey
    split at last <;> try exact last ▸ mapped
    subst dst
    intro key part hit
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase] at hit
    split at hit
    · cases hit
      exact ⟨(mapped _ _ addedKey).1,(mapped _ _ endKey).2⟩
    · split at hit
      · cases hit
      · exact mapped _ _ hit
  · exact old _ got

theorem ParentRegions.of_growth {h s k} (src : SourceFacts h s) (growth : KernelFrame.Grows s.external k) :
    ParentRegions k :=
  growth.induct_state (A := ParentRegions) (src.extra.prefixData src.machine).bssValid.forkRegions
    (fun _ _ _ _ _ upper prior => growRegions prior upper)

theorem ParentRegions.noPast {k : KernelData} (rows : ParentRegions k) (access addr count) :
    k.pastEndStop? ⟨0⟩ access addr count = none := by
  cases sp : k.space? ⟨0⟩ with
  | none => simp [KernelData.pastEndStop?, sp]
  | some space =>
    simp only [KernelData.pastEndStop?, sp]
    generalize bound : space.accessiblePrefix k.backing access addr count = n
    by_cases less : n < count
    · cases seen : space.mappingAt? (addr+n) with
      | none => simp [bound,less,seen,guard,bind,Option.bind,pure,Pure.pure,failure,Alternative.failure]
      | some m =>
        have noFile := ParentBssValid.mapping_noFile (sp := space) (fun key rg hit => by
          rcases (rows space sp key rg hit).1 with eq | eq <;> rw [eq] <;> rfl) seen
        have safe : k.pastEndMayBeMapped m = false := by simp [KernelData.pastEndMayBeMapped,noFile]
        simp [bound,less,seen,guard,bind,Option.bind,pure,Pure.pure,safe,failure,Alternative.failure]
    · simp [bound,less,guard,bind,Option.bind,pure,Pure.pure,failure,Alternative.failure]

namespace AttemptRead

theorem userBytes {k : KernelData} {t sp} (regions : ParentRegions k)
    (caller : k.currentTask? = some t) (sid : t.space = ⟨0⟩) (space : k.currentSpace? = some sp)
    (addr : BitVec 64) (count : Nat) : WriteStep k (readUserBytes addr count) := by
  apply liftStep
  intro g frame
  have same : g = {k with backing := g.backing} := frame
  have caller' : g.currentTask? = some t := by rw [same]; exact caller
  have space' : g.currentSpace? = some sp := by rw [same]; exact space
  have regions' : ParentRegions g := by rw [same]; exact regions
  have state : ReadStep g (get : SysM Context) := fun _ kernel scope => ⟨kernel,scope,Nat.le_refl _⟩
  have memory : ReadStep g getAddressSpace := by
    intro c kernel scope
    have op : getAddressSpace.run c = .ok (sp,c) := by
      simp only [getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,kernel,space']; rfl
    rw [op]; exact ⟨kernel,scope,Nat.le_refl _⟩
  unfold readUserBytes
  apply ReadStep.of_bind (ReadStep.access _ _ _ ?_)
  · intro _
    repeat' (try dsimp only) <;> first
      | with_reducible apply ReadStep.of_pure
      | with_reducible refine ReadStep.of_bind state (fun _ => ?_)
      | with_reducible refine ReadStep.of_bind memory (fun _ => ?_)
      | with_reducible refine ReadStep.of_bind (ReadStep.successOr _ _) (fun _ => ?_)
      | split
  · intro task atTask
    cases Option.some.inj (caller'.symm.trans atTask)
    rw [sid]; exact regions'.noPast ..

end AttemptRead
end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
