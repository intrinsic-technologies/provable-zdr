import ProvableZdr.Gate.Proof.CrossTaskWalk

/-! Page-table origins across syscall stack-growth retries. -/

namespace ProvableZdr.Gate.Proof.PageStep
open Spec Spec.Gate LinuxUser LinuxUserProofs
open LinuxUserProofs.VM

private abbrev Region := AddressSpace.Region
private abbrev Mapping := AddressSpace.Mapping

private theorem boundary {sp : AddressSpace} {start n f : Nat} {r : Region}
    (first : sp.regions[f]? = some r) (lo : f ≤ start+n) (hi : start+n < f+r.pageCount)
    (last : ∀ j, f < j → j ≤ start+n → sp.regions[j]? = none)
    (pos : 0 < n) (back : Nat) (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (sp.mapPages start back n perm kind true).regions[start+n]? =
      some (r.slice (start+n-f) (f+r.pageCount-(start+n))) := by
  let stop := start+n
  change _ = some (r.slice (stop-f) (f+r.pageCount-stop))
  unfold AddressSpace.mapPages
  rw [mapRegion_regions _ _ _ _ (Nat.ne_of_gt pos)]
  rw [Std.TreeMap.getElem?_insert, ite_eq_right (by simp only [Nat.compare_eq_eq]; omega)]
  obtain ⟨pre,post,order⟩ := List.append_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr first)
  have sorted := sp.regions.ordered_keys_toList
  rw [order,List.pairwise_append] at sorted
  have after : ∀ x ∈ post, stop < x.1 := by
    intro x mem
    have gt : f < x.1 := Nat.compare_eq_lt.mp ((List.pairwise_cons.mp sorted.2.1).1 x mem)
    apply Nat.lt_of_not_ge
    intro le
    have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
      (show x ∈ sp.regions.toList by rw [order]; simp [mem])
    rw [last x.1 gt le] at entry; contradiction
  rw [order,List.flatMap_append,List.flatMap_cons,List.foldl_append,List.foldl_append]
  rw [getElem?_foldl_insert_of_not_mem]
  · by_cases same : f = stop
    · subst f
      rw [outside_of_apart _ (Or.inr (Nat.le_refl _))]
      simp only [List.foldl_cons,List.foldl_nil,Std.TreeMap.getElem?_insert_self]
      congr 1
      cases r; simp [AddressSpace.Region.slice, stop, AddressSpace.BackingKind.advance]
      all_goals split <;> simp_all
    · have lt : f < stop := by omega
      have a : ¬ f+r.pageCount ≤ start := by omega
      have b : ¬ start+n ≤ f := by omega
      simp only [AddressSpace.Region.outside, Bool.or_eq_true, decide_eq_true_eq, a, b,
        or_self, ↓reduceIte, hi, List.foldl_append,List.foldl_cons,List.foldl_nil,
        Std.TreeMap.getElem?_insert_self]
      rfl
  · intro x mem eq
    obtain ⟨y,hy,part⟩ := List.mem_flatMap.mp mem
    rw [outside_of_apart _ (Or.inr (Nat.le_of_lt (after y hy)))] at part
    cases List.mem_singleton.mp part
    exact (Nat.ne_of_gt (after y hy)) eq

private abbrev Selected (r : Region) := r.kind = .privateAnonymous ∧ r.permissions.write = true
private def AtRegion (sp : AddressSpace) (p : Nat) : Prop :=
  ∃ f r, sp.region? p = some (f,r) ∧ Selected r

private abbrev keptRegion := privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.keptRegion
private abbrev predCases := @(privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_cases)
private abbrev predNone := @(privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_none)

private theorem fromMax {sp : AddressSpace} {f p r}
    (max : sp.regions.getEntryLE? p = some (f,r)) :
    AtRegion sp p ↔ p < f+r.pageCount ∧ Selected r := by
  by_cases hp : p < f+r.pageCount
  · have reg : sp.region? p = some (f,r) := by simp [AddressSpace.region?,max,hp]
    constructor
    · rintro ⟨j,v,atR,sel⟩; cases Option.some.inj (reg.symm.trans atR); exact ⟨hp,sel⟩
    · exact fun h => ⟨f,r,reg,h.2⟩
  · simp [AtRegion,AddressSpace.region?,max,hp]

/-- Away from the fresh interval, only the region at its upper end can have a
different start. Its end, permissions and backing kind determine selection there. -/
private theorem outside {sp u : AddressSpace} {start stop f key : Nat} {r new : Region}
    (orig : sp.regions[f]? = some r) (fLe : f ≤ stop)
    (last : ∀ j, f < j → j ≤ stop → sp.regions[j]? = none)
    (kept : ∀ j, j < start ∨ stop < j → u.regions[j]? = (sp.regions[j]?).map (keptRegion start j))
    (bound : key ≤ stop) (atKey : u.regions[key]? = some new)
    (gap : ∀ j, key < j → j ≤ stop → u.regions[j]? = none)
    (cover : key + new.pageCount ≤ f+r.pageCount) (sel : Selected new → Selected r)
    {p : Nat} (apart : p < start ∨ stop ≤ p) (span : start ≤ stop) :
    AtRegion u p → AtRegion sp p := by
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


private theorem anonAdvance (k : AddressSpace.BackingKind) (n : Nat) :
    k.advance n = .privateAnonymous ↔ k = .privateAnonymous := by
  cases k <;> simp [AddressSpace.BackingKind.advance]

private theorem selectedMapping {sp : AddressSpace} {p pb : Nat} :
    (∃ m, sp.mapping? p = some m ∧ m.backing = some pb ∧ PeerSel 0 m) ↔
    (sp.pages[p]?).bind (·.backing) = some pb ∧ AtRegion sp p := by
  unfold AddressSpace.mapping? AtRegion PeerSel
  cases data : sp.pages[p]? <;> cases reg : sp.region? p with
  | none => simp [Std.TreeMap.get?_eq_getElem?,data]
  | some fr =>
    rcases fr with ⟨f,r⟩
    simp [Std.TreeMap.get?_eq_getElem?,data,AddressSpace.Region.mapping,Selected,anonAdvance]
    all_goals
      intro _
      constructor
      · exact fun h => ⟨f,r,⟨rfl,rfl⟩,h⟩
      · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h

private def afterGrow (mapped : AddressSpace) (start n : Nat) : AddressSpace :=
  match mapped.regions.get? start, mapped.regions.get? (start+n) with
  | some added, some previous =>
    let a := {added with wipeOnFork := previous.wipeOnFork}
    if !a.mayMerge previous then mapped else
      {mapped with regions := (mapped.regions.erase (start+n)).insert start {a with pageCount := n+previous.pageCount}}
  | _,_ => mapped

private theorem regionsOutside (sp : AddressSpace) (start n back : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) {m : Mapping} (upper : sp.mapping? (start+n) = some m)
    (pos : 0 < n) {p : Nat} (apart : p < start ∨ start+n ≤ p) :
    AtRegion (afterGrow (sp.mapPages start back n perm kind true) start n) p → AtRegion sp p := by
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
    have prevKey : mapped.regions[start+n]? = some prev := boundary found le hi last pos back perm kind
    have length : prev.pageCount = f+r.pageCount-(start+n) := rfl
    have prevSel : Selected prev → Selected r := fun h => ⟨(anonAdvance ..).mp h.1,h.2⟩
    change AtRegion (afterGrow mapped start n) p → _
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
        exact ⟨merge.2 ▸ ((anonAdvance ..).2 selected.1),merge.1.1.1.1 ▸ selected.2⟩


/-- A selected writable anonymous parent page surviving growth comes from an earlier
parent mapping or from the newly allocated interval. -/
theorem growth_parent_origin {k : KernelData} {start n stack}
    (upper : k.mappingAt? ⟨0⟩ ((start+n)*BackingStore.pageSize) = some stack)
    {addr pb} (page : ParentPageAt PeerSel
      (StackGrowth.grow k ⟨0⟩ start n stack.permissions stack.kind) addr pb) :
    (∃ a, ParentPageAt PeerSel k a pb) ∨ k.backing.nextPage ≤ pb := by
  obtain ⟨grown,m,atG,atM,bk,sel⟩ := page
  obtain ⟨sp,atSp,upper⟩ := Option.bind_eq_some_iff.mp upper
  by_cases zero : n = 0
  · subst n; simp only [StackGrowth.grow,beq_self_eq_true,ite_true] at atG
    exact .inl ⟨addr,grown,m,atG,atM,bk,sel⟩
  let mapped := sp.mapPages start k.backing.nextPage n stack.permissions stack.kind true
  have result : grown = afterGrow mapped start n := by
    change k.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp at atSp
    simp only [StackGrowth.grow,beq_iff_eq,zero,ite_false,KernelData.space?,KernelData.mapFreshPages,
      KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,KernelData.modifySpace,
      Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,atSp,Option.map_some] at atG
    exact (Option.some.inj atG).symm
  let q := addr / BackingStore.pageSize
  have both := (selectedMapping (sp := grown) (p := q) (pb := pb)).mp ⟨m,atM,bk,sel⟩
  have raw := both.1
  obtain ⟨_,other,pages⟩ := stackGrowth_pages k ⟨0⟩ sp atSp start n stack.permissions stack.kind
  cases Option.some.inj (other.symm.trans atG)
  rw [pages] at raw
  unfold AddressSpace.mapPages at raw
  rw [mapRegion_pages _ _ _ _ zero] at raw
  split at raw
  · have eq : k.backing.nextPage + (q-start) = pb := Option.some.inj raw
    exact .inr (eq ▸ Nat.le_add_right _ _)
  · rename_i away
    change ¬(start ≤ q ∧ q < start+n) at away
    have reg := both.2
    rw [result] at reg
    have bound : sp.mapping? (start+n) = some stack := by
      simpa only [AddressSpace.mappingAt?, Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] using upper
    have old := regionsOutside sp start n k.backing.nextPage stack.permissions stack.kind bound
      (Nat.pos_of_ne_zero zero) (p := q) (by omega) reg
    obtain ⟨prev,hit,back,selected⟩ := selectedMapping.mpr ⟨raw,old⟩
    exact .inl ⟨addr,sp,prev,atSp,hit,back,selected⟩

/-- A syscall retry reads the mapping immediately above its new pages and grows the stack
with that mapping's permissions and kind. The fresh interval and the surviving old regions
give a page frame even when the upper mapping lies inside an existing region. -/
theorem retryGrowth {k : KernelData} {id : AddressSpaceId} {start n stack}
    (upper : k.mappingAt? id ((start+n)*BackingStore.pageSize) = some stack) :
    PageStep k (StackGrowth.grow k id start n stack.permissions stack.kind) := by
  apply PageStep.grow
  rintro rfl addr pb page
  exact growth_parent_origin upper page

end ProvableZdr.Gate.Proof.PageStep
