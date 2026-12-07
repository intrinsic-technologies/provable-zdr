import LinuxUserProofs.VM.ImagePages
import LinuxUserProofs.Memory.Regions
import LinuxUserProofs.Memory.BackingStore
import LinuxUserProofs.Memory.Location

namespace ProvableZdr.Gate.Proof.KernelFrame.ForkCopy
open LinuxUser LinuxUserProofs

def dupEntry (space : AddressSpace) (acc : AddressSpace × BackingStore)
    (x : Nat × AddressSpace.Page) : AddressSpace × BackingStore :=
  let (child, store) := acc
  let (page, data) := x
  Id.run do
    let some (_, region) := space.region? page | return (child, store)
    let some source := data.backing | return (child, store)
    match region.kind, data.fileState with
    | .sharedAnonymous, _ | .sharedFile .., _ | .privateFile _, .file => return (child, store)
    | _, _ =>
      let (target, store) := store.allocate
      let store := if region.wipeOnFork then store.clearPages target 1
        else store.copyPage source target
      return ({ child with pages := child.pages.insert page { data with backing := some target } }, store)

theorem dupEntry_spec (sp : AddressSpace) (acc : AddressSpace × BackingStore)
    (x : Nat × AddressSpace.Page) :
    let next := dupEntry sp acc x
    acc.2.nextPage ≤ next.2.nextPage ∧
    (∀ pb off, pb < acc.2.nextPage → off < BackingStore.pageSize →
      next.2.read pb off = acc.2.read pb off) ∧
    (next.1.pages = acc.1.pages ∨
      next.1.pages = acc.1.pages.insert x.1 { x.2 with backing := some acc.2.nextPage }) := by
  rcases acc with ⟨child, store⟩
  rcases x with ⟨q, data⟩
  simp only [dupEntry, Id.run, pure]
  cases hreg : sp.region? q with
  | none => exact ⟨Nat.le_refl _, fun _ _ _ _ => rfl, Or.inl rfl⟩
  | some pair =>
    cases hbk : data.backing with
    | none => exact ⟨Nat.le_refl _, fun _ _ _ _ => rfl, Or.inl rfl⟩
    | some src =>
      dsimp only
      split <;> try exact ⟨Nat.le_refl _, fun _ _ _ _ => rfl, Or.inl rfl⟩
      split
      · refine ⟨Nat.le_succ _, fun pb off hlo hoff => ?_, Or.inr rfl⟩
        change ((store.allocate 1).2.clearPages store.nextPage 1).read pb off = store.read pb off
        rw [VM.read_clearPages_outside (store.allocate 1).2 store.nextPage 1 pb off hoff
          (fun h => Nat.not_le_of_lt hlo h.1)]
        rfl
      · refine ⟨Nat.le_succ _, fun pb off hlo hoff => ?_, Or.inr rfl⟩
        change ((store.allocate 1).2.copyPage src store.nextPage).read pb off = store.read pb off
        have hdiv : (pb * BackingStore.pageSize + off) / BackingStore.pageSize = pb :=
          LinuxUserProofs.Memory.pageOf_eq_of_lt pb off hoff
        rw [LinuxUserProofs.Memory.read_copyPage, hdiv, ite_eq_right (Nat.ne_of_lt hlo)]
        rfl

/-- Each copied page receives the old allocation cursor, which is advanced before
the next page is visited. Shared and absent pages leave the accumulator alone. -/
private theorem dupEntry_allocation (sp : AddressSpace) (acc : AddressSpace × BackingStore)
    (x : Nat × AddressSpace.Page) :
    let next := dupEntry sp acc x
    next = acc ∨ (next.1.pages = acc.1.pages.insert x.1 {x.2 with backing := some acc.2.nextPage} ∧
      next.2.nextPage = acc.2.nextPage + 1) := by
  rcases acc with ⟨ch, st⟩
  rcases x with ⟨q, d⟩
  simp only [dupEntry, Id.run, pure]
  repeat' first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩ | split

/-- Distinct virtual pages in a duplicated space retain distinct backing pages.
A fresh private copy cannot alias any previously allocated page. -/
theorem duplicate_unique {sp : AddressSpace} {old : BackingStore}
    (allocated : ∀ q p : Nat, (sp.pages[q]?).bind (·.backing) = some p → p < old.nextPage)
    (unique : ∀ i j p : Nat, (sp.pages[i]?).bind (·.backing) = some p →
      (sp.pages[j]?).bind (·.backing) = some p → i = j) :
    ∀ i j p : Nat, ((sp.duplicate old).1.pages[i]?).bind (·.backing) = some p →
      ((sp.duplicate old).1.pages[j]?).bind (·.backing) = some p → i = j := by
  let Valid := fun (acc : AddressSpace × BackingStore) =>
    (∀ q p : Nat, (acc.1.pages[q]?).bind (·.backing) = some p → p < acc.2.nextPage) ∧
    ∀ i j p : Nat, (acc.1.pages[i]?).bind (·.backing) = some p →
      (acc.1.pages[j]?).bind (·.backing) = some p → i = j
  suffices Valid (sp.duplicate old) from this.2
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := Valid) _ _ ⟨allocated, unique⟩
  rintro acc ⟨bound, inj⟩ ⟨q, d⟩ _
  change Valid (dupEntry sp acc (q, d))
  rcases dupEntry_allocation sp acc (q, d) with same | ⟨pages, cursor⟩
  · rw [same]; exact ⟨bound, inj⟩
  · let next := dupEntry sp acc (q,d)
    have atQ : (next.1.pages[q]?).bind (·.backing) = some acc.2.nextPage := by
      rw [show next.1.pages = _ from pages, Std.TreeMap.getElem?_insert_self]; rfl
    have away (i : Nat) (ne : i ≠ q) : next.1.pages[i]? = acc.1.pages[i]? := by
      rw [show next.1.pages = _ from pages, Std.TreeMap.getElem?_insert,
        ite_eq_right (fun h => ne (Nat.compare_eq_eq.mp h).symm)]
    constructor
    · intro i p hit
      rw [cursor]
      by_cases eq : i = q
      · subst i
        exact Option.some.inj (hit.symm.trans atQ) ▸ Nat.lt_succ_self _
      · rw [away i eq] at hit
        exact Nat.lt_succ_of_lt (bound i p hit)
    · intro i j p a b
      by_cases hi : i = q <;> by_cases hj : j = q
      · exact hi.trans hj.symm
      · subst i
        rw [away j hj] at b
        exact False.elim (Nat.ne_of_lt (bound j p b) (Option.some.inj (a.symm.trans atQ)))
      · subst j
        rw [away i hi] at a
        exact False.elim (Nat.ne_of_lt (bound i p a) (Option.some.inj (b.symm.trans atQ)))
      · rw [away i hi] at a
        rw [away j hj] at b
        exact inj i j p a b

private def SamePage (q : Nat) (d : AddressSpace.Page) (source : Nat) (old : BackingStore)
    (acc : AddressSpace × BackingStore) : Prop :=
  ∃ p, acc.1.pages[q]? = some {d with backing := some p} ∧ p < acc.2.nextPage ∧
    ∀ off < BackingStore.pageSize, acc.2.read p off = old.read source off

private theorem copied_page {sp : AddressSpace} {q first data r src} {old : BackingStore}
    (slot : sp.pages[q]? = some data) (region : sp.region? q = some (first,r))
    (back : data.backing = some src) (low : src < old.nextPage) (keep : r.wipeOnFork = false) :
    SamePage q data src old (sp.duplicate old) := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  let S := fun (acc : AddressSpace × BackingStore) =>
    SamePage q data src old acc ∧ src < acc.2.nextPage ∧
      ∀ off < BackingStore.pageSize, acc.2.read src off = old.read src off
  apply And.left (b := _) (a := SamePage ..)
  change S (sp.pages.toList.foldl (dupEntry sp) _)
  apply List.foldlRecOn
  · refine ⟨⟨src, ?_, low, fun _ _ => rfl⟩, low, fun _ _ => rfl⟩
    simpa only [← back] using slot
  · rintro ⟨ch, st⟩ ⟨⟨p, atQ, bound, read⟩, srcBound, srcRead⟩ ⟨page,d⟩ mem
    have spec := dupEntry_spec sp (ch,st) (page,d)
    refine ⟨?_, Nat.lt_of_lt_of_le srcBound spec.1, fun off ho => (spec.2.1 _ _ srcBound ho).trans (srcRead off ho)⟩
    by_cases eq : page = q
    · subst page
      have equal : d = data := Option.some.inj ((Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem).symm.trans slot)
      subst d
      have fresh : SamePage q data src old
          ({ch with pages := ch.pages.insert q {backing := some st.nextPage, fileState := data.fileState}},
            (st.allocate 1).2.copyPage src st.nextPage) := by
        refine ⟨st.nextPage, Std.TreeMap.getElem?_insert_self, Nat.lt_succ_self _, ?_⟩
        intro off ho
        have page : (st.nextPage * BackingStore.pageSize + off) / BackingStore.pageSize = st.nextPage :=
          LinuxUserProofs.Memory.pageOf_eq_of_lt _ _ ho
        rw [LinuxUserProofs.Memory.read_copyPage, page, ite_eq_left rfl]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ho]
        exact srcRead off ho
      have same : SamePage q data src old (ch,st) := ⟨p, atQ, bound, read⟩
      simp only [dupEntry, region, back, keep, Bool.false_eq_true, ite_false, Id.run, pure]
      split <;> first | exact same | exact fresh
    · refine ⟨p, ?_, Nat.lt_of_lt_of_le bound spec.1, fun off ho => (spec.2.1 _ _ bound ho).trans (read off ho)⟩
      rcases spec.2.2 with rows | rows
      · rw [rows]; exact atQ
      · rw [rows, Std.TreeMap.getElem?_insert, ite_eq_right (fun h => eq (Nat.compare_eq_eq.mp h))]
        exact atQ

private theorem duplicate_regions (sp : AddressSpace) (old : BackingStore) :
    (sp.duplicate old).1.regions = sp.regions.map (fun _ r => {r with locked := false}) := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := fun acc : AddressSpace × BackingStore =>
    acc.1.regions = sp.regions.map (fun _ r => {r with locked := false})) _ _ rfl
  rintro ⟨ch,st⟩ ih ⟨page,d⟩ _
  dsimp only [Id.run, pure]
  repeat' first | exact ih | split

private theorem duplicate_region (sp : AddressSpace) (old : BackingStore) (q : Nat) :
    (sp.duplicate old).1.region? q = (sp.region? q).map (fun (start,r) => (start,{r with locked := false})) := by
  unfold AddressSpace.region?
  rw [duplicate_regions, LinuxUserProofs.Memory.Regions.getEntryLE?_eq_findRev?,
    LinuxUserProofs.Memory.Regions.getEntryLE?_eq_findRev?, Std.TreeMap.toList_map]
  simp only [List.findRev?_eq_find?_reverse, ← List.map_reverse, List.find?_map, Function.comp_def]
  generalize sp.regions.toList.reverse.find? (fun e => decide (e.1 ≤ q)) = x
  cases x with
  | none => rfl
  | some z => simp only [Option.map_some, Option.filter_some]; split <;> rfl

theorem mapping {sp : AddressSpace} {store : BackingStore} {addr : Nat} {m : AddressSpace.Mapping} {src}
    (hit : sp.mappingAt? addr = some m) (back : m.backing = some src) (low : src < store.nextPage)
    (unwiped : ∀ p r, sp.regions.get? p = some r → r.wipeOnFork = false) :
    ∃ target, (sp.duplicate store).1.mappingAt? addr = some {m with backing := some target} ∧
      ∀ off < BackingStore.pageSize, (sp.duplicate store).2.read target off = store.read src off := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
  obtain ⟨data, slot, ⟨start,r⟩, reg, rfl⟩ := hit
  have row := (LinuxUserProofs.Memory.Regions.region?_eq_some sp _ _ reg).1
  obtain ⟨p, page, _, read⟩ := copied_page slot reg back low (unwiped _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row))
  refine ⟨p, ?_, read⟩
  simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, Std.TreeMap.get?_eq_getElem?, page,
    duplicate_region, reg, Option.map_some, Option.bind_some, bind, Option.bind]
  rfl

end ProvableZdr.Gate.Proof.KernelFrame.ForkCopy
