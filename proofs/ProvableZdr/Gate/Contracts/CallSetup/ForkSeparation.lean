import ProvableZdr.Gate.Contracts.CallSetup.ForkMemory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs

private abbrev ForkImage := AddressSpace × BackingStore

private def forkPage (source : AddressSpace) (st : ForkImage) (kv : Nat × AddressSpace.Page) : ForkImage :=
  let (child, store) := st
  let (page, data) := kv
  match source.region? page, data.backing with
  | some (_,region), some fromPage =>
    match region.kind,data.fileState with
    | .sharedAnonymous, _ | .sharedFile .., _ | .privateFile _, .file => st
    | _, _ =>
      let target := store.nextPage
      let allocated := (store.allocate 1).2
      let newStore := if region.wipeOnFork then allocated.clearPages target 1
        else allocated.copyPage fromPage target
      ({child with pages := child.pages.insert page {data with backing := some target}},newStore)
  | _, _ => st

private def misses (child : AddressSpace) (key page : Nat) : Prop :=
  (child.pages[key]?).bind (·.backing) ≠ some page

private theorem new_page {child : AddressSpace} {store : BackingStore} {old key vpn : Nat}
    {data : AddressSpace.Page} (below : old < store.nextPage) :
    (misses child key old → misses {child with pages := child.pages.insert vpn {data with backing := some store.nextPage}} key old) ∧
    misses {child with pages := child.pages.insert vpn {data with backing := some store.nextPage}} vpn old := by
  have ne := Nat.ne_of_gt below
  constructor
  · intro prior
    unfold misses at prior ⊢
    rw [Std.TreeMap.getElem?_insert]
    split <;> simp_all
  · simp [misses,ne]

private theorem fork_page_keeps (source : AddressSpace) (st : ForkImage) (item : Nat × AddressSpace.Page)
    {old key : Nat} (below : old < st.2.nextPage) :
    old < (forkPage source st item).2.nextPage ∧
    (misses st.1 key old → misses (forkPage source st item).1 key old) := by
  obtain ⟨child,store⟩ := st
  obtain ⟨vpn,data⟩ := item
  cases region : source.region? vpn with
  | none => simp [forkPage,region,below]
  | some pair =>
    obtain ⟨start,r⟩ := pair
    cases origin : data.backing with
    | none => simp [forkPage,region,origin,below]
    | some p =>
      have kept := (new_page (child := child) (data := data) (key := key) (vpn := vpn) below).1
      have unchanged : old < store.nextPage ∧ (misses child key old → misses child key old) := ⟨below,id⟩
      cases kind : r.kind <;> cases state : data.fileState <;> cases wipe : r.wipeOnFork <;>
        first
        | simpa [forkPage,region,origin,kind,state,wipe] using unchanged
        | constructor
          · simpa [forkPage,region,origin,kind,state,wipe,BackingStore.allocate,
              BackingStore.clearPages,BackingStore.copyPage] using Nat.lt_succ_of_lt below
          · simpa [forkPage,region,origin,kind,state,wipe] using kept

private theorem fork_fold_keeps (source : AddressSpace) (items : List (Nat × AddressSpace.Page))
    (st : ForkImage) {key old : Nat} (below : old < st.2.nextPage) :
    old < (items.foldl (forkPage source) st).2.nextPage ∧
    (misses st.1 key old → misses (items.foldl (forkPage source) st).1 key old) := by
  induction items generalizing st with
  | nil => exact ⟨below,id⟩
  | cons item rest ih =>
    obtain ⟨bound,keeps⟩ := fork_page_keeps source st item (key := key) below
    obtain ⟨last,holds⟩ := ih _ bound
    exact ⟨last,holds ∘ keeps⟩

private theorem fork_fold (space : AddressSpace) (old : BackingStore) :
    space.duplicate old = space.pages.toList.foldl (forkPage space)
      ({space with regions := space.regions.map (fun _ r => {r with locked := false})},old) := by
  unfold AddressSpace.duplicate
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply congrArg (fun f => List.foldl f _ _)
  funext st item
  obtain ⟨child,store⟩ := st
  obtain ⟨key,d⟩ := item
  cases region : space.region? key with
  | none => simp [forkPage,region]
  | some pair =>
    obtain ⟨_,r⟩ := pair
    cases b : d.backing with
    | none => simp [forkPage,region,b]
    | some bp =>
      cases k : r.kind <;> cases f : d.fileState <;> simp [forkPage,region,b,k,f,BackingStore.allocate,Id.run] <;> rfl

/-- Fork copies both anonymous private pages and ELF image pages to fresh backing. No
virtual page in the child, including an alias at a different address, retains the old ID. -/
theorem fork_excludes_private_parent_page {h s} (m : Control.MachineControl h s) {space : AddressSpace}
    (found : s.external.space? ⟨0⟩ = some space) {key start p : Nat} {data : AddressSpace.Page}
    {r : AddressSpace.Region} (region : space.region? key = some (start,r))
    (privatePage : r.kind = .privateAnonymous ∨ r.kind = .elfImage) (resident : space.pages[key]? = some data)
    (back : data.backing = some p) (other : Nat) :
    (((space.duplicate s.external.backing).1.pages[other]?).bind (·.backing)) ≠ some p := by
  have here : (space.pages[key]?).bind (·.backing) = some p := by simp [resident,back]
  have pages := m.backingPages space found
  have old := pages.allocated key p here
  let initial : ForkImage := ({space with regions := space.regions.map (fun _ r => {r with locked := false})},s.external.backing)
  rw [fork_fold]
  change misses (space.pages.toList.foldl (forkPage space) initial).1 other p
  by_cases same : other = key
  · subst other
    obtain ⟨pre,post,decomp⟩ := List.append_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr resident)
    rw [decomp,List.foldl_append,List.foldl_cons]
    let mid := pre.foldl (forkPage space) initial
    have bd : p < mid.2.nextPage := (fork_fold_keeps space pre initial (key := key) old).1
    apply (fork_fold_keeps space post _ (fork_page_keeps space mid (key,data) (key := key) bd).1).2
    have fresh := (new_page (child := mid.1) (data := data) (vpn := key) (key := key) bd).2
    rcases privatePage with kind | kind <;> simpa [forkPage,region,back,kind] using fresh
  · apply (fork_fold_keeps space _ initial old).2
    intro hit
    exact same (pages.unique other key p hit here)

end ProvableZdr.Gate.Proof.CallSetup
