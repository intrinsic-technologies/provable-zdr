import ProvableZdr.Gate.Proof.Machine.Extra.CopyRangeTransport
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.CopyGrowth
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM

private abbrev Region := AddressSpace.Region
private abbrev Mapping := AddressSpace.Mapping
private abbrev Page := AddressSpace.Page

private def AtRegion (sp : AddressSpace) (p : Nat) (data : Page) (m : Mapping) : Prop :=
  ∃ f r, sp.region? p = some (f,r) ∧ r.mapping (p-f) data = m

private abbrev upperSlice := @(privconst% ProvableZdr.Gate.Proof.CrossTaskRetryGrowth ProvableZdr.Gate.Proof.PageStep.boundary)
private abbrev afterGrow := privconst% ProvableZdr.Gate.Proof.CrossTaskRetryGrowth ProvableZdr.Gate.Proof.PageStep.afterGrow
private abbrev advanceAdd := privconst% LinuxUserProofs.VM.StackGrowth LinuxUserProofs.VM.advance_add
private abbrev keptRegion := privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.keptRegion
private abbrev predCases := @(privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_cases)
private abbrev predNone := @(privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.predecessor_none)

private theorem fromMax {sp : AddressSpace} {f p r data m}
    (max : sp.regions.getEntryLE? p = some (f,r)) :
    AtRegion sp p data m ↔ p < f+r.pageCount ∧ r.mapping (p-f) data = m := by
  by_cases hp : p < f+r.pageCount
  · have reg : sp.region? p = some (f,r) := by simp [AddressSpace.region?,max,hp]
    constructor
    · rintro ⟨j,v,atR,sel⟩; cases Option.some.inj (reg.symm.trans atR); exact ⟨hp,sel⟩
    · exact fun h => ⟨f,r,reg,h.2⟩
  · simp [AtRegion,AddressSpace.region?,max,hp]

/-- Away from the fresh interval, only the region at its upper end can have a
different start. The merged region describes the same page at its new offset. -/
private theorem outside {sp u : AddressSpace} {start stop f key : Nat} {r new : Region}
    (orig : sp.regions[f]? = some r) (fLe : f ≤ stop)
    (last : ∀ j, f < j → j ≤ stop → sp.regions[j]? = none)
    (kept : ∀ j, j < start ∨ stop < j → u.regions[j]? = (sp.regions[j]?).map (keptRegion start j))
    (bound : key ≤ stop) (atKey : u.regions[key]? = some new)
    (gap : ∀ j, key < j → j ≤ stop → u.regions[j]? = none)
    (cover : key + new.pageCount ≤ f+r.pageCount) {p : Nat} {data : Page} {m : Mapping}
    (sel : stop ≤ p → new.mapping (p-key) data = m → r.mapping (p-f) data = m)
    (apart : p < start ∨ stop ≤ p) (span : start ≤ stop) :
    AtRegion u p data m → AtRegion sp p data m := by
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
        exact fun h => ⟨Nat.lt_of_lt_of_le h.1 cover,sel high h.2⟩


private theorem regionsOutside (sp : AddressSpace) (start n back : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) {m : Mapping} (upper : sp.mapping? (start+n) = some m)
    (pos : 0 < n) {p : Nat} {data : Page} {mout : Mapping} (apart : p < start ∨ start+n ≤ p) :
    AtRegion (afterGrow (sp.mapPages start back n perm kind true) start n) p data mout → AtRegion sp p data mout := by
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
    have prevKey : mapped.regions[start+n]? = some prev := upperSlice found le hi last pos back perm kind
    have length : prev.pageCount = f+r.pageCount-(start+n) := rfl
    have prevSel (high : start+n ≤ p) : prev.mapping (p-(start+n)) data = r.mapping (p-f) data := by
      simp only [prev,AddressSpace.Region.slice,AddressSpace.Region.mapping,advanceAdd]
      rw [show start+n-f+(p-(start+n)) = p-f by omega]
    change AtRegion (afterGrow mapped start n) p data mout → _
    unfold afterGrow
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Gate.Proof.CrossTaskRetryGrowth `ProvableZdr.Gate.Proof.PageStep.afterGrow))))
    simp only [Std.TreeMap.get?_eq_getElem?,own.1,prevKey]
    split
    · exact outside found le last kept (Nat.le_refl _) prevKey (fun _ a b => (Nat.not_lt_of_ge b a).elim)
        (by rw [length]; omega) (fun hi h => (prevSel hi).symm.trans h) apart (by omega)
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
      · intro high equal
        have merge : ({fresh with wipeOnFork := prev.wipeOnFork} : Region).mayMerge prev = true := by
          simpa only [Bool.not_eq_true',Bool.not_eq_false] using merged
        simp only [AddressSpace.Region.mayMerge,Bool.and_eq_true,beq_iff_eq] at merge
        apply (prevSel high).symm.trans
        have same : ext.mapping (p-start) data = prev.mapping (p-(start+n)) data := by
          have kindEq : kind.advance n = prev.kind := merge.2
          have perms : perm = prev.permissions := merge.1.1.1.1
          have down : true = prev.growsDown := merge.1.1.1.2
          simp only [ext,fresh,AddressSpace.Region.mapping,← kindEq,advanceAdd,← perms,← down]
          rw [show n+(p-(start+n)) = p-start by omega]
        exact same.symm.trans equal

/-- A mapping with no backing after growth comes from the same virtual page
before growth. Every page inside the fresh interval has allocated backing. -/
theorem missing_backing_origin {k : KernelData} {id sid : AddressSpaceId} {start n stack addr m}
    (upper : k.mappingAt? id ((start+n)*BackingStore.pageSize) = some stack)
    (mapped : (StackGrowth.grow k id start n stack.permissions stack.kind).mappingAt? sid addr = some m)
    (missing : m.backing = none) : k.mappingAt? sid addr = some m := by
  by_cases other : id ≠ sid
  · have same : (StackGrowth.grow k id start n stack.permissions stack.kind).space? sid = k.space? sid := by
      unfold StackGrowth.grow
      split
      · rfl
      · rw [TwoProcessFrame.modifySpace_peer _ other _]
        exact TwoProcessFrame.modifySpace_peer _ other _
    simpa only [KernelData.mappingAt?,same] using mapped
  obtain rfl := Classical.not_not.mp other
  obtain ⟨sp,atSp,atUpper⟩ := Option.bind_eq_some_iff.mp upper
  obtain ⟨grown,atG,hit⟩ := Option.bind_eq_some_iff.mp mapped
  by_cases zero : n = 0
  · subst n
    simp only [StackGrowth.grow,beq_self_eq_true,ite_true] at atG
    cases Option.some.inj (atG.symm.trans atSp)
    simpa only [KernelData.mappingAt?,atSp,Option.bind_some] using hit
  let q := addr / BackingStore.pageSize
  obtain ⟨data,dataG,reg,used,view⟩ := (show ∃ data, grown.pages[q]? = some data ∧
      ∃ reg, grown.region? q = some reg ∧ reg.2.mapping (q-reg.1) data = m from by
    obtain ⟨data,row,selected⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨reg,seen,eq⟩ := Option.bind_eq_some_iff.mp selected
    exact ⟨data,row,reg,seen,Option.some.inj eq⟩)
  have hole : data.backing = none := by rw [← view] at missing; exact missing
  obtain ⟨_,atOther,pages⟩ := stackGrowth_pages k id sp atSp start n stack.permissions stack.kind
  cases Option.some.inj (atOther.symm.trans atG)
  rw [pages] at dataG
  unfold AddressSpace.mapPages at dataG
  rw [mapRegion_pages _ _ _ _ zero] at dataG
  split at dataG
  · cases dataG; contradiction
  · rename_i away
    change ¬(start ≤ q ∧ q < start+n) at away
    let mappedSpace := sp.mapPages start k.backing.nextPage n stack.permissions stack.kind true
    have result : grown = afterGrow mappedSpace start n := by
      change k.spaces[id]? = some sp at atSp
      simp only [StackGrowth.grow,beq_iff_eq,zero,ite_false,KernelData.space?,KernelData.mapFreshPages,
        KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,KernelData.modifySpace,
        Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,atSp,Option.map_some] at atG
      exact (Option.some.inj atG).symm
    have bound : sp.mapping? (start+n) = some stack := by
      simpa only [AddressSpace.mappingAt?,Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] using atUpper
    have observed : AtRegion grown q data m := ⟨reg.1,reg.2,used,view⟩
    rw [result] at observed
    obtain ⟨f,r,old,eq⟩ := regionsOutside sp start n k.backing.nextPage stack.permissions stack.kind bound
      (Nat.pos_of_ne_zero zero) (p := q) (by omega) observed
    simp only [KernelData.mappingAt?,atSp,Option.bind_some,AddressSpace.mappingAt?,AddressSpace.mapping?,Std.TreeMap.get?_eq_getElem?]
    change (do let d ← sp.pages[q]?; let (j,v) ← sp.region? q; pure (v.mapping (q-j) d)) = some m
    simp [dataG,old,eq]

/-- Saved user-buffer subranges stay clear of past-EOF stops through every
stack retry, including retries that merge with or split an adjacent file VMA. -/
theorem copyRanges_after_growth {k u t access bs done left}
    (grown : KernelFrame.Grows k u) (ranges : copyRanges k t access bs done left) :
    copyRanges u t access bs done left := by
  apply grown.induct_state (A := fun v => copyRanges v t access bs done left) ranges
  intro v id start count region upper old
  apply copyRanges_of_mapping old
  intro b mem i within m mapped allows gap
  have absent : m.backing = none := Option.isNone_iff_eq_none.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gap).1).1
  refine ⟨m,missing_backing_origin upper mapped absent,allows,?_⟩
  have fs : (StackGrowth.grow v id start count region.permissions region.kind).fileSystem = v.fileSystem := by
    unfold StackGrowth.grow
    split <;> rfl
  simpa only [KernelData.pastEndMayBeMapped,fs] using gap

/-- A successful retry can grow several mappings before it uses its saved
arguments. Every wait keeps the same operands in the resulting kernel. -/
theorem waitArgs_after_growth {s : KernelState} {k id t e w}
    (growth : KernelFrame.Grows s.external k) (args : waitArgs s id t e w) :
    waitArgs {s with external := k} id t e w := by
  cases w <;> first | exact args | exact copyRanges_after_growth growth args | skip
  case socket sock =>
    cases sock <;> first | exact args | skip
    rename_i vs
    cases vs <;> first
        | exact args
        | exact copyRanges_after_growth growth args
        | exact ⟨copyRanges_after_growth growth args.1,args.2⟩

/-- Only the address spaces and their backing change when a retry grows its stack. -/
theorem kernel_after_growth {k u : KernelData} (growth : KernelFrame.Grows k u) :
    u = {k with spaces := u.spaces, backing := u.backing} := by
  induction growth with
  | refl => rfl
  | grow _ _ _ _ _ _ prior =>
    unfold StackGrowth.grow
    split
    · exact prior
    · rw [prior]; rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop.CopyGrowth
