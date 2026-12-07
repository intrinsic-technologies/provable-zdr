import ProvableZdr.Mallocng.Public.DedicatedOutcome
import ProvableZdr.Mallocng.AllocSlot.MappedSeparate

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)
open AllocSlot (groupRegion GroupApart HasBacking)

/-- Attach the returned metadata address to the already charged group mapping. -/
def attachOwner (H : HeapState) (r : Region) (owner : BitVec 64) : HeapState :=
  {H with regions:=H.regions.erase r++[{r with kind:=.group owner}]}

theorem attachOwner_pages {H : HeapState} {r : Region} (hr : r∈H.regions)
    (pending : r.kind=.group 0) (owner : BitVec 64) :
    (attachOwner H r owner).dataPages=H.dataPages := by
  let q := {r with kind:=.group owner}
  have sumPerm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have e := sumPerm ((List.perm_cons_erase hr).map Region.dataPages)
  simp only [List.map_cons,List.sum_cons] at e
  simp only [attachOwner,HeapState.dataPages,List.map_append,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  change _+q.dataPages+_=_
  have same : q.dataPages=r.dataPages := by unfold q Region.dataPages; rw [pending]
  omega

theorem attach_owner {E H m} {r : Region} (inv : HeapInv E m H) (hr : r∈H.regions)
    (pending : r.kind=.group 0) (owner : BitVec 64) :
    HeapInv E m (attachOwner H r owner) ∧
    (∀ g : Meta, Within g.extent r.range → GroupApart (attachOwner H r owner) g) := by
  let q := {r with kind:=.group owner}
  let old := {H with regions:=H.regions.erase r}
  have gone := inv.1.unmapGroup pending (fun hz => (inv.1.layout.meta_ne_zero (List.mem_append_left _ hz)) rfl)
  have wf : HeapWF E old := gone.withSpent H.spent
  have uniq : H.regions.Nodup := inv.1.regionsDisjoint.imp_of_mem (by
    intro a b ha hb apart eq;subst b;have pos := inv.1.regionsPos _ ha
    change a.base.toNat+a.len≤a.base.toNat ∨ a.base.toNat+a.len≤a.base.toNat at apart
    omega)
  have sep (t : Region) (ht : t∈old.regions) : NumDisjoint t.range q.range :=
    show NumDisjoint t.range r.range from inv.1.layout.regions_disjoint (List.mem_of_mem_erase ht) hr ((List.Nodup.mem_erase_iff uniq).mp ht).1
  have pair := List.pairwise_append.mpr ⟨wf.regionsDisjoint,List.pairwise_singleton _ _,
    fun t ht b hb => (List.mem_singleton.mp hb) ▸ sep t ht⟩
  have now : HeapWF E (attachOwner H r owner) := by
    apply wf.addRegions (N:=[q]) pair
    all_goals intro b hb; obtain rfl := List.mem_singleton.mp hb
    · exact inv.1.regionsBelowTaskSize r hr
    · exact inv.1.regionsForeign r hr
    · exact inv.1.regionsCode r hr
    · exact inv.1.regionsCtx r hr
    · exact inv.1.staticApart r hr
    · exact inv.1.regionsPos r hr
    · exact inv.1.regionsAboveZero r hr
  have either {t : Region} (h : t∈(attachOwner H r owner).regions) : t∈H.regions ∨ t=q := by
    rcases List.mem_append.mp h with old|new
    · exact .inl (List.mem_of_mem_erase old)
    · exact .inr (List.mem_singleton.mp new)
  have charge := attachOwner_pages hr pending owner
  refine ⟨⟨now,⟨inv.2.1.fields,?_,inv.2.1.ctxRW⟩,⟨?_,?_,?_,inv.2.2.foreignMapped,inv.2.2.brk⟩⟩,
    fun g inside => GroupApart.newMapping (r:=q) wf now inside⟩
  · intro t ht rw;rcases either ht with old|rfl
    · exact inv.2.1.rw t old rw
    · exact inv.2.1.rw r hr (by rw [pending];rfl)
  · rw [charge];exact inv.2.2.budget
  · intro t ht x lo hi p a loc;rcases either ht with old|rfl
    · exact inv.2.2.noFile t old x lo hi p a loc
    · exact inv.2.2.noFile r hr x lo hi p a loc
  · intro t ht x lo hi;rcases either ht with old|rfl
    · exact inv.2.2.regionsAnon t old x lo hi
    · exact inv.2.2.regionsAnon r hr x lo hi

end ProvableZdr.Mallocng.Malloc.Public
