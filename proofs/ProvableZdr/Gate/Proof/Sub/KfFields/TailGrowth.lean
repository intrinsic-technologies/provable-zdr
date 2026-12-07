import ProvableZdr.Gate.Proof.CrossTaskRetryGrowth
import LinuxUserProofs.Process.MappingFrame

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TailGrowth
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM

private abbrev Region := AddressSpace.Region
private abbrev Mapping := AddressSpace.Mapping

def privateFile : AddressSpace.BackingKind → Option FileId
  | .privateFile page => some page.file
  | _ => none

private theorem privateFile_advance (k : AddressSpace.BackingKind) (n : Nat) :
    privateFile (k.advance n) = privateFile k := by cases k <;> rfl

private abbrev Selected (want : AddressSpace.Permissions × Option FileId) (r : Region) :=
  (r.permissions, privateFile r.kind) = want

private def AtRegion (want : AddressSpace.Permissions × Option FileId) (sp : AddressSpace) (p : Nat) : Prop :=
  ∃ f r, sp.region? p = some (f,r) ∧ Selected want r

/- The predecessor argument generalizes CrossTaskRetryGrowth from
private anonymous writable regions to arbitrary permissions and private-file IDs. -/
private abbrev keptRegion := privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.keptRegion
private abbrev predCases := @(privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_cases)
private abbrev predNone := @(privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_none)

private theorem fromMax {want} {sp : AddressSpace} {f p r}
    (max : sp.regions.getEntryLE? p = some (f,r)) :
    AtRegion want sp p ↔ p < f+r.pageCount ∧ Selected want r := by
  by_cases hp : p < f+r.pageCount
  · have reg : sp.region? p = some (f,r) := by simp [AddressSpace.region?,max,hp]
    constructor
    · rintro ⟨j,v,atR,sel⟩; cases Option.some.inj (reg.symm.trans atR); exact ⟨hp,sel⟩
    · exact fun h => ⟨f,r,reg,h.2⟩
  · simp [AtRegion,AddressSpace.region?,max,hp]

/-- Away from the fresh interval, only the region at its upper end can have a
different start. Its end, permissions and backing kind determine selection there. -/
private theorem outside {want} {sp u : AddressSpace} {start stop f key : Nat} {r new : Region}
    (orig : sp.regions[f]? = some r) (fLe : f ≤ stop)
    (last : ∀ j, f < j → j ≤ stop → sp.regions[j]? = none)
    (kept : ∀ j, j < start ∨ stop < j → u.regions[j]? = (sp.regions[j]?).map (keptRegion start j))
    (bound : key ≤ stop) (atKey : u.regions[key]? = some new)
    (gap : ∀ j, key < j → j ≤ stop → u.regions[j]? = none)
    (cover : key + new.pageCount ≤ f+r.pageCount) (sel : Selected want new → Selected want r)
    {p : Nat} (apart : p < start ∨ stop ≤ p) (span : start ≤ stop) :
    AtRegion want u p → AtRegion want sp p := by
  rcases apart with low | high
  · rcases predCases sp.regions p with empty | ⟨j,reg,old,le,highest⟩
    · have none := predNone u.regions p fun j hj => by
        rw [kept j (.inl (by omega)),empty j hj]; rfl
      simp [AtRegion,AddressSpace.region?,none]
    · have newMax := getEntryLE?_of_max u.regions
        (show u.regions[j]? = some (keptRegion start j reg) by rw [kept j (.inl (by omega)),old]; rfl) le (by
          intro x v got hx
          apply Nat.le_of_not_gt; intro gt
          rw [kept x (.inl (by omega)),highest x gt hx] at got; cases got)
      have oldMax := getEntryLE?_of_max sp.regions old le (by
        intro x v got hx
        apply Nat.le_of_not_gt; intro gt; rw [highest x gt hx] at got; cases got)
      rw [fromMax newMax,fromMax oldMax]
      have lt : j < start := by omega
      have shape : keptRegion start j reg = {reg with pageCount := min reg.pageCount (start-j)} := by
        change (if j < start then _ else _) = _; rw [ite_eq_left lt]
      rw [shape]
      exact fun h => ⟨Nat.lt_of_lt_of_le h.1 (Nat.add_le_add_left (Nat.min_le_left ..) _),h.2⟩
  · rcases predCases sp.regions p with empty | ⟨j,reg,old,le,highest⟩
    · rw [empty f (by omega)] at orig; cases orig
    · by_cases above : stop < j
      · have same (x : Nat) (hx : stop < x) : u.regions[x]? = sp.regions[x]? := by
          rw [kept x (.inr hx)]
          cases sp.regions[x]? with
          | none => rfl
          | some r =>
            change some (if x < start then _ else r) = some r
            rw [ite_eq_right (by omega)]
        have left := getEntryLE?_of_max u.regions ((same j above).trans old) le (by
          intro x v got hx; apply Nat.le_of_not_gt; intro gt
          rw [same x (by omega),highest x gt hx] at got; cases got)
        have right := getEntryLE?_of_max sp.regions old le (by
          intro x v got hx; apply Nat.le_of_not_gt; intro gt
          rw [highest x gt hx] at got; cases got)
        exact (fromMax right).2 ∘ (fromMax left).1
      · have eq : j = f := by
          apply Nat.le_antisymm
          · apply Nat.le_of_not_gt; intro gt; rw [last j gt (by omega)] at old; cases old
          · apply Nat.le_of_not_gt; intro gt; rw [highest f gt (by omega)] at orig; cases orig
        subst j
        cases Option.some.inj (orig.symm.trans old)
        have left := getEntryLE?_of_max u.regions atKey (show key ≤ p by omega) (by
          intro x v got hx; apply Nat.le_of_not_gt; intro gt
          by_cases mid : x ≤ stop
          · rw [gap x gt mid] at got; cases got
          · rw [kept x (.inr (by omega)),highest x (by omega) hx] at got; cases got)
        have right := getEntryLE?_of_max sp.regions orig le (by
          intro x v got hx; apply Nat.le_of_not_gt; intro gt
          rw [highest x gt hx] at got; cases got)
        rw [fromMax left,fromMax right]
        exact fun h => ⟨Nat.lt_of_lt_of_le h.1 cover,sel h.2⟩


private def afterGrow (mapped : AddressSpace) (start n : Nat) : AddressSpace :=
  match mapped.regions.get? start, mapped.regions.get? (start+n) with
  | some added, some previous =>
    let a := {added with wipeOnFork := previous.wipeOnFork}
    if !a.mayMerge previous then mapped else
      {mapped with regions := (mapped.regions.erase (start+n)).insert start {a with pageCount := n+previous.pageCount}}
  | _,_ => mapped

private theorem regionsOutside {want} (sp : AddressSpace) (start n back : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) {m : Mapping} (upper : sp.mapping? (start+n) = some m)
    (pos : 0 < n) {p : Nat} (apart : p < start ∨ start+n ≤ p) :
    AtRegion want (afterGrow (sp.mapPages start back n perm kind true) start n) p → AtRegion want sp p := by
  let mapped := sp.mapPages start back n perm kind true
  let fresh : Region := {pageCount := n, permissions := perm, kind, growsDown := true}
  have own : VM.Owns mapped start fresh := owns_mapRegion_new sp start _ _ pos
  have kept (j : Nat) (out : j < start ∨ start+n < j) :
      mapped.regions[j]? = (sp.regions[j]?).map (keptRegion start j) :=
    (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.mapPages_kept_region)
      sp start back n j perm kind true (by omega) out
  rcases predCases sp.regions (start+n) with empty | ⟨f,r,found,le,last⟩
  · have none := predNone sp.regions (start+n) empty
    simp [AddressSpace.mapping?,AddressSpace.region?,none,bind,Option.bind] at upper
    split at upper <;> cases upper
  · have max := getEntryLE?_of_max sp.regions found le (by
      intro j v hit h; apply Nat.le_of_not_gt; intro gt; rw [last j gt h] at hit; cases hit)
    have hi : start+n < f+r.pageCount := by
      apply Nat.lt_of_not_ge; intro bad
      have absent : sp.region? (start+n) = none := by simp [AddressSpace.region?,max,bad]
      simp [AddressSpace.mapping?,absent,bind,Option.bind] at upper
      split at upper <;> cases upper
    let prev := r.slice (start+n-f) (f+r.pageCount-(start+n))
    have prevKey : mapped.regions[start+n]? = some prev := (privconst% ProvableZdr.Gate.Proof.CrossTaskRetryGrowth ProvableZdr.Gate.Proof.PageStep.boundary) found le hi last pos back perm kind
    have length : prev.pageCount = f+r.pageCount-(start+n) := rfl
    have prevSel : Selected want prev → Selected want r := by
      intro h
      simpa only [Selected,prev,AddressSpace.Region.slice,privateFile_advance] using h
    change AtRegion want (afterGrow mapped start n) p → _
    simp only [afterGrow,Std.TreeMap.get?_eq_getElem?,own.1,prevKey]
    split
    · exact outside found le last kept (Nat.le_refl _) prevKey (fun _ a b => (Nat.not_lt_of_ge b a).elim)
        (by rw [length]; omega) prevSel apart (by omega)
    · rename_i merged
      let ext : Region := {fresh with pageCount := n+prev.pageCount, wipeOnFork := prev.wipeOnFork}
      let u := {mapped with regions := (mapped.regions.erase (start+n)).insert start ext}
      apply outside (u := u) found le last (key := start) (new := ext) _ (by omega)
        Std.TreeMap.getElem?_insert_self _ (by change start+(n+prev.pageCount) ≤ _; rw [length]; omega) _ apart (by omega)
      · intro j out
        simp only [u,Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,
          show ¬start=j by omega,show ¬start+n=j by omega,↓reduceIte]
        exact kept _ out
      · intro j gt h
        simp only [u,Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,
          show ¬start=j by omega,↓reduceIte]
        split
        · rfl
        · rename_i ne
          cases entry : mapped.regions[j]? with
          | none => rfl
          | some v =>
            rcases own.2.2 _ _ entry (by omega) with h1 | h2
            · omega
            · change start+n ≤ j at h2; omega
      · intro selected
        apply prevSel
        have merge : ({fresh with wipeOnFork := prev.wipeOnFork} : Region).mayMerge prev = true := by
          simpa only [Bool.not_eq_true',Bool.not_eq_false] using merged
        simp only [AddressSpace.Region.mayMerge,Bool.and_eq_true,beq_iff_eq] at merge
        change (prev.permissions, privateFile prev.kind) = want
        change (perm, privateFile kind) = want at selected
        rw [←merge.1.1.1.1,←merge.2]
        simpa only [privateFile_advance] using selected



/-- An old backing page after a stack expansion came from the same virtual
address. The page state, VMA permissions and identity of a private file survive
the clipping and optional merge at the upper boundary. -/
theorem old_mapping {k : KernelData} {id start n stack sp grown a m pb}
    (upper : k.mappingAt? id ((start+n)*BackingStore.pageSize) = some stack)
    (vm : k.space? id = some sp)
    (newVm : (StackGrowth.grow k id start n stack.permissions stack.kind).space? id = some grown)
    (mappedAt : grown.mappingAt? a = some m) (back : m.backing = some pb) (low : pb < k.backing.nextPage) :
    ∃ before, sp.mappingAt? a = some before ∧ before.backing = some pb ∧
      before.fileState = m.fileState ∧ before.permissions = m.permissions ∧ privateFile before.kind = privateFile m.kind := by
  by_cases zero : n = 0
  · subst n; simp only [StackGrowth.grow,beq_self_eq_true,ite_true,vm,Option.some.injEq] at newVm
    subst grown; exact ⟨m,mappedAt,back,rfl,rfl,rfl⟩
  let mapped := sp.mapPages start k.backing.nextPage n stack.permissions stack.kind true
  have result : grown = afterGrow mapped start n := by
    change k.spaces[id]? = some sp at vm
    simp only [StackGrowth.grow,beq_iff_eq,zero,ite_false,KernelData.space?,KernelData.mapFreshPages,
      KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,KernelData.modifySpace,
      Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,vm,Option.map_some] at newVm
    exact (Option.some.inj newVm).symm
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at mappedAt
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at mappedAt
  obtain ⟨d,data,⟨f,r⟩,reg,rfl⟩ := mappedAt
  let q := a / BackingStore.pageSize
  change grown.pages[q]? = some d at data
  obtain ⟨_,other,pages⟩ := stackGrowth_pages k id sp vm start n stack.permissions stack.kind
  cases Option.some.inj (other.symm.trans newVm)
  rw [pages] at data
  unfold AddressSpace.mapPages at data
  rw [mapRegion_pages _ _ _ _ zero] at data
  split at data
  · rename_i inside
    cases data
    have eq : k.backing.nextPage+(q-start) = pb := Option.some.inj back
    exact (Nat.not_le_of_lt low (eq ▸ Nat.le_add_right _ _)).elim
  · rename_i outside
    change ¬(start ≤ q ∧ q < start+n) at outside
    have atNew : AtRegion (r.permissions,privateFile r.kind) (afterGrow mapped start n) q :=
      result ▸ ⟨f,r,reg,rfl⟩
    have mappedAbove : sp.mapping? (start+n) = some stack := by
      change (k.space? id).bind _ = _ at upper
      simpa only [vm,Option.bind_some,AddressSpace.mappingAt?,Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] using upper
    obtain ⟨j,v,was,label⟩ := regionsOutside sp start n k.backing.nextPage stack.permissions stack.kind
      mappedAbove (Nat.pos_of_ne_zero zero) (p := q) (by omega) atNew
    refine ⟨v.mapping (q-j) d,?_,back,rfl,congrArg Prod.fst label,?_⟩
    · change (do
        let data ← sp.pages[q]?
        let (g,u) ← sp.region? q
        pure (u.mapping (q-g) data)) = _
      simp only [data,was,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    · change privateFile (v.kind.advance _) = privateFile (r.kind.advance _)
      simpa only [privateFile_advance] using congrArg Prod.snd label

theorem peer_space (k : KernelData) {id other : AddressSpaceId} (diff : id ≠ other)
    (start n : Nat) (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow k id start n perm kind).space? other = k.space? other := by
  unfold StackGrowth.grow
  split
  · rfl
  · rw [TwoProcessFrame.modifySpace_peer _ diff _]
    unfold KernelData.mapFreshPages
    rw [TwoProcessFrame.modifySpace_peer _ diff _]
    rfl

/-- The effective write bit only observes the PTE's residency and file-copy
state, the logical permission, and whether the mapping is private-file-backed. -/
theorem page_write_eq {a b : AddressSpace.Mapping} (back : a.backing = b.backing)
    (state : a.fileState = b.fileState) (perm : a.permissions = b.permissions)
    (kind : privateFile a.kind = privateFile b.kind) : a.pagePermissions.write = b.pagePermissions.write := by
  cases ka : a.kind <;> cases kb : b.kind <;>
    simp only [AddressSpace.Mapping.pagePermissions,ka,kb,back,state,perm] <;>
    cases p : b.backing <;> cases st : b.fileState <;>
    simp_all [privateFile]



end ProvableZdr.Gate.Proof.Sub.KfFields.TailGrowth
