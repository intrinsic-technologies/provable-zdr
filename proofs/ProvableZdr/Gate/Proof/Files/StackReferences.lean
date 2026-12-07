import ProvableZdr.Gate.Proof.Files.OpenExecution

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

local macro "kindBound" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.BootReferences `ProvableZdr.Gate.Proof.Files.kindBound))
local macro "partBound" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.BootReferences `ProvableZdr.Gate.Proof.Files.partBound))
local macro "advanceBound" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.BootReferences `ProvableZdr.Gate.Proof.Files.advanceBound))

private def spaceBelow (n : Nat) (space : AddressSpace) : Prop :=
  (∀ i, space.executable = some i → i < n) ∧ (∀ i, space.interpreter = some i → i < n) ∧
    regionsBelow n space

private theorem modSpace {k n} (old : BoundedReferences n k) (id : AddressSpaceId)
    (f : AddressSpace → AddressSpace) (keep : ∀ sp, spaceBelow n sp → spaceBelow n (f sp)) :
    BoundedReferences n (k.modifySpace id f) := by
  refine ⟨old.tree,old.cwd,old.opened,?_,old.execs⟩
  rintro ⟨sid,sp⟩ mem
  have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.spaces.modify id f)[sid]? = some sp at lookup
  rw [Std.TreeMap.getElem?_modify] at lookup
  split at lookup
  · rename_i cmp
    have same : id = sid := Std.LawfulEqCmp.eq_of_compare cmp
    subst sid
    cases was : k.spaces[id]? with
    | none => rw [was] at lookup; contradiction
    | some before =>
      rw [was] at lookup
      cases lookup
      obtain ⟨exe,interp,reg⟩ := old.spaces (id,before) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
      obtain ⟨newExe,newInterp,newReg⟩ :=
        keep before ⟨exe,interp,fun {i r} hr => reg (i,r) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hr)⟩
      exact ⟨newExe,newInterp,fun p hp => newReg (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)⟩
  · exact old.spaces (sid,sp) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup)

private theorem unmapped {n sp} (old : spaceBelow n sp) (start count : Nat) :
    spaceBelow n (sp.unmapPages start count) := by
  unfold AddressSpace.unmapPages
  split
  · exact old
  · refine ⟨old.1,old.2.1,?_⟩
    intro i r found
    rcases VM.getElem?_foldl_insert _ _ found with mem | empty
    · obtain ⟨⟨_,prior⟩,member,piece⟩ := List.mem_flatMap.mp mem
      exact partBound (old.2.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)) piece
    · simp at empty

private theorem mapped {n sp} (old : spaceBelow n sp) (start : Nat) (r : AddressSpace.Region)
    (atPage : Nat → AddressSpace.Page) (small : kindBound n r.kind) :
    spaceBelow n (sp.mapRegion start r atPage) := by
  unfold AddressSpace.mapRegion
  split
  · exact old
  · have base := unmapped old start r.pageCount
    refine ⟨base.1,base.2.1,?_⟩
    intro i piece eq
    change ((sp.unmapPages start r.pageCount).regions.insert start r)[i]? = some piece at eq
    rw [Std.TreeMap.getElem?_insert] at eq
    split at eq
    · cases eq; exact small
    · exact base.2.2 eq

theorem mapping_file_bound {k n sid addr m} (old : BoundedReferences n k)
    (atAddr : k.mappingAt? sid addr = some m) : kindBound n m.kind := by
  unfold KernelData.mappingAt? at atAddr
  obtain ⟨sp,lookup,found⟩ := Option.bind_eq_some_iff.mp atAddr
  obtain ⟨_,_,reg⟩ := old.spaces (sid,sp) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup)
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at found
  obtain ⟨data,_,tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨first,r⟩,src,found⟩ := Option.bind_eq_some_iff.mp tail
  cases found
  exact advanceBound (reg (first,r) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (VM.region_mem_of_lookup src))) _

theorem grow_references {k n id start count perm kind} (old : BoundedReferences n k)
    (small : kindBound n kind) : BoundedReferences n (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow
  split
  · exact old
  · apply modSpace
    · unfold KernelData.mapFreshPages
      apply modSpace (show BoundedReferences n (k.allocateZeroed count).2 from
        ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩)
      intro sp bound
      apply mapped bound _ _ _ small
    · intro sp bound
      split <;> try exact bound
      rename_i added previous addedAt _
      dsimp only
      split <;> try exact bound
      refine ⟨bound.1,bound.2.1,?_⟩
      intro i r found
      change ((sp.regions.erase (start + count)).insert start _)[i]? = some r at found
      rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found; exact bound.2.2 (i := start) (r := added) addedAt
      · rw [Std.TreeMap.getElem?_erase] at found
        split at found <;> first | contradiction | exact bound.2.2 found

private theorem grow_tree (k : KernelData) (id start count perm kind) :
    (StackGrowth.grow k id start count perm kind).fileSystem = k.fileSystem := by
  unfold StackGrowth.grow
  split <;> rfl

/-- Growth copies the kind of the kernel's existing mapping. A file-backed mapping
cannot introduce a new FileId during a syscall retry. -/
theorem growing_references {α} (body : SysM α)
    (preserves : ∀ {ctx next value}, BoundedReferences ctx.kernel.fileSystem.nextFile ctx.kernel →
      body.run ctx = .ok (value,next) → BoundedReferences next.kernel.fileSystem.nextFile next.kernel)
    {ctx next value} (old : BoundedReferences ctx.kernel.fileSystem.nextFile ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (value,next)) :
    BoundedReferences next.kernel.fileSystem.nextFile next.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran
  generalize answersEq : ctx.answers = answers at ran
  rw [stateEq] at old
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack mapping
        apply ih _ _ _ ran
        rw [grow_tree]
        exact grow_references old (mapping_file_bound old mapping)
      · contradiction
    · rename_i answer mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact preserves (next := mid) old ok
    · contradiction

end ProvableZdr.Gate.Proof.Files
