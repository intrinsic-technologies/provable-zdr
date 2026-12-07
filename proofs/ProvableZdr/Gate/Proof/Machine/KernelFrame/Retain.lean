import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReleaseWalk
import LinuxUserProofs.VM.Close

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- File contents and resident space entries keep their backing pages live during release. -/
def ReferencedPage (k : KernelData) (pb : Nat) : Prop :=
  pb ∈ k.fileSystem.pages ∨ ∃ (id : AddressSpaceId) (sp : AddressSpace) (q : Nat) (p : AddressSpace.Page),
    k.space? id = some sp ∧ sp.pages[q]? = some p ∧ p.backing = some pb

theorem ReferencedPage.of_mapping {k : KernelData} {id sp addr m pb}
    (space : k.space? id = some sp) (mapped : sp.mappingAt? addr = some m) (back : m.backing = some pb) :
    ReferencedPage k pb := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at mapped
  obtain ⟨p, row, ⟨start, region⟩, _, rfl⟩ := mapped
  exact .inr ⟨id, sp, _, p, space, row, back⟩

theorem ReferencedPage.of_origin {k u : KernelData} {pb} (page : ReferencedPage u pb)
    (fs : u.fileSystem = k.fileSystem) (spaces : ∀ id sp, u.space? id = some sp → k.space? id = some sp) :
    ReferencedPage k pb := by
  rcases page with file | ⟨id,sp,q,p,vm,row,back⟩
  · exact .inl (fs ▸ file)
  · exact .inr ⟨id,sp,q,p,spaces id sp vm,row,back⟩

private theorem keep_fold {α} {pb : Nat} {f : Std.TreeSet Nat → α → Std.TreeSet Nat}
    (keeps : ∀ (acc : Std.TreeSet Nat) (x : α), acc.contains pb = true → (f acc x).contains pb = true)
    (xs : List α) (acc : Std.TreeSet Nat) (held : acc.contains pb = true) : (xs.foldl f acc).contains pb = true := by
  induction xs generalizing acc with
  | nil => exact held
  | cons x xs ih => exact ih _ (keeps _ x held)

private theorem keep_member {α} {pb : Nat} {f : Std.TreeSet Nat → α → Std.TreeSet Nat}
    (keeps : ∀ (acc : Std.TreeSet Nat) (x : α), acc.contains pb = true → (f acc x).contains pb = true)
    {x : α} (adds : ∀ acc, (f acc x).contains pb = true)
    {xs : List α} (present : x ∈ xs) (acc : Std.TreeSet Nat) : (xs.foldl f acc).contains pb = true := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem present
  rw [List.foldl_append, List.foldl_cons]
  exact keep_fold keeps after _ (adds _)

private def collectPage (acc : Std.TreeSet Nat) (p : Nat × AddressSpace.Page) :=
  p.2.backing.elim acc (fun id => acc.insert id)

private theorem collectPage_keeps (pb : Nat) (acc : Std.TreeSet Nat) (p : Nat × AddressSpace.Page)
    (held : acc.contains pb = true) : (collectPage acc p).contains pb = true := by
  cases stored : p.2.backing <;> simp [collectPage, stored, Std.TreeSet.contains_insert, held]

private def collectSpace (acc : Std.TreeSet Nat) (item : AddressSpaceId × AddressSpace) :=
  item.2.pages.foldl (fun held _ page => page.backing.elim held (fun id => held.insert id)) acc

private theorem collectSpace_keeps (pb : Nat) (acc : Std.TreeSet Nat) (item : AddressSpaceId × AddressSpace)
    (held : acc.contains pb = true) : (collectSpace acc item).contains pb = true := by
  unfold collectSpace
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact keep_fold (collectPage_keeps pb) _ _ held

/-- Backing collection keeps each byte referenced by a file or by any surviving address space. -/
theorem retain_referenced_read {k : KernelData} {pb off : Nat} (used : ReferencedPage k pb)
    (bound : off < BackingStore.pageSize) :
    ((privconst% LinuxUser.ProcessExit LinuxUser.KernelData.retainBacking) k).backing.read pb off = k.backing.read pb off := by
  let held := k.spaces.toList.foldl collectSpace (Std.TreeSet.ofList k.fileSystem.pages)
  have inSpaces : held.contains pb = true := by
    rcases used with file | ⟨id,sp,q,p,vm,row,back⟩
    · apply keep_fold (collectSpace_keeps pb)
      simpa [Std.TreeSet.contains_ofList] using file
    · apply keep_member (collectSpace_keeps pb) (x := (id,sp)) _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr vm)
      intro acc
      unfold collectSpace
      rw [Std.TreeMap.foldl_eq_foldl_toList]
      apply keep_member (collectPage_keeps pb) (x := (q,p)) _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row)
      intro entry
      simp [collectPage, back, Std.TreeSet.contains_insert]
  have withDriver : (k.withDriverPages held).contains pb = true := by
    unfold KernelData.withDriverPages
    rw [Std.TreeMap.foldl_eq_foldl_toList]
    apply keep_fold (fun acc _ present => ?_) _ _ inSpaces
    simp [Std.TreeSet.contains_insert, present]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.ProcessExit `LinuxUser.KernelData.retainBacking))))
  dsimp only [BackingStore.read]
  rw [LinuxUserProofs.Memory.pageOf_eq_of_lt pb off bound, Std.TreeMap.getElem?_filter']
  have exactHeld : (k.withDriverPages (k.spaces.foldl (fun ids _ space => space.pages.foldl
      (fun seen _ p => p.backing.elim seen (fun id => seen.insert id)) ids) (Std.TreeSet.ofList k.fileSystem.pages))).contains pb = true := by
    rw [Std.TreeMap.foldl_eq_foldl_toList]
    exact withDriver
  cases lookup : k.backing.pages[pb]? with
  | none => rfl
  | some data => simp [Option.filter, exactHeld]

end ProvableZdr.Gate.Proof.KernelFrame
