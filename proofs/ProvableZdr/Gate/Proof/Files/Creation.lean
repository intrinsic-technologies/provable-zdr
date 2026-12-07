import ProvableZdr.Gate.Proof.Network

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

private theorem root_create (fs : FileSystem) (md : FileMetadata) :
    (fs.createRegular 0 Llama2c.ckptName md 7).root? = fs.root? := by
  let setEntry := fun (d : Directory) => d.insert Llama2c.ckptName 7
  let parents := fun (_ : FileId) (d : Directory) => d.parent
  have mapped : ((fs.directories.modify 0 setEntry).map parents).toList =
      (fs.directories.map parents).toList := by
    apply Std.TreeMap.Equiv.toList_eq
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro k
    simp only [Std.TreeMap.getElem?_map, Std.TreeMap.getElem?_modify]
    split <;> rename_i h
    · have eq : 0 = k := Std.LawfulEqCmp.eq_of_compare h
      subst k
      cases fs.directories[0]? <;> rfl
    · rfl
  have same := congrArg (fun (xs : List (FileId × FileId)) =>
    (xs.find? fun p => p.2 == p.1).map Prod.fst) mapped
  change ((fs.directories.modify 0 setEntry).toList.find? fun p => p.2.parent == p.1).map Prod.fst =
    (fs.directories.toList.find? fun p => p.2.parent == p.1).map Prod.fst
  simpa only [Std.TreeMap.toList_map, List.find?_map, Option.map_map, Function.comp_def]
    using same

private def charge (p : FileId × FileContents) : Nat :=
  p.2.pages.length * BackingStore.pageSize

private theorem capacity_create (fs : FileSystem) :
    (fs.contents.insert 7 (.known 0 {})).toList.foldl (fun n p => n + charge p) 0 ≤
      fs.contents.toList.foldl (fun n p => n + charge p) 0 := by
  have weigh (xs : List (FileId × FileContents)) :
      (xs.map charge).sum = xs.foldl (fun n p => n + charge p) 0 := by
    rw [List.sum_eq_foldl_nat, List.foldl_map]
  have skip (test : FileId × FileContents → Bool) (xs : List (FileId × FileContents)) :
      ((xs.filter test).map charge).sum ≤ (xs.map charge).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih =>
      cases h : test a <;> simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.sum_cons] <;> omega
  rw [← weigh, ← weigh]
  have equal := (Std.TreeMap.toList_insert_perm (t := fs.contents)
    (k := 7) (v := FileContents.known 0 {})).map charge
  rw [equal.sum_nat]
  simpa only [List.map_cons, List.sum_cons, show charge (7, .known 0 {}) = 0 from rfl, Nat.zero_add] using skip (fun p => decide (¬ (7 == p.1) = true)) fs.contents.toList

/-- Both a completed create and a later open failure can expose this filesystem update. -/
theorem onlyModelFile_of_create_bytes {e : Edge} {md : FileMetadata}
    (shape : ModelFileShape e.before.external.fileSystem)
    (actor : e.actor = some pid1) (writer : ModelWriter e)
    (next : e.before.external.fileSystem.nextFile = 7)
    (tree : e.after.external.fileSystem =
      e.before.external.fileSystem.createRegular 0 Llama2c.ckptName md 7)
    (kind : md.kind = .regular) (mode : md.mode = 0o444)
    (owner : md.owner = 0) (group : md.group = 0)
    (backing : ∀ p ∈ e.after.external.fileSystem.pages, ∀ off < BackingStore.pageSize,
      e.after.external.backing.read p off = e.before.external.backing.read p off) : OnlyModelFile e := by
  let fs := e.before.external.fileSystem
  let changeDir := fun (d : Directory) => d.insert Llama2c.ckptName 7
  obtain ⟨old, oldFound⟩ := Option.isSome_iff_exists.mp shape.directory
  have dir : (fs.directories.modify 0 changeDir).get? 0 = some (changeDir old) := by
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self]
    exact congrArg (Option.map changeDir) oldFound
  unfold OnlyModelFile
  dsimp only
  rw [tree]
  refine ⟨.inr writer, ⟨shape.root, (root_create _ _).trans shape.root, ?_⟩,
    .inr ⟨next,rfl,actor⟩, ?_, Nat.le_trans (capacity_create fs) shape.capacity, ?_, ?_, ?_, ?_, ?_⟩
  · change ((fs.directories.modify 0 changeDir).get? 0).isSome = true
    rw [dir]; rfl
  · intro md' found
    change (fs.metadata.insert 7 md)[7]? = some md' at found
    rw [Std.TreeMap.getElem?_insert_self] at found
    cases found
    refine ⟨kind,mode,owner,group, changeDir old, dir, ?_⟩
    exact Std.TreeMap.getElem?_insert_self
  · intro k ne
    change fs.metadata[k]? = (fs.metadata.insert 7 md)[k]?
    simp [Std.TreeMap.getElem?_insert, Ne.symm ne]
  · intro k ne
    change fs.contents[k]? = (fs.contents.insert 7 (.known 0 {}))[k]?
    simp [Std.TreeMap.getElem?_insert, Ne.symm ne]
  · intro k ne
    change fs.directories[k]? = (fs.directories.modify 0 changeDir)[k]?
    simp [Std.TreeMap.getElem?_modify, Ne.symm ne]
  · intro d found
    change (fs.directories.modify 0 changeDir).get? 0 = some d at found
    rw [dir] at found
    cases found
    refine ⟨old,oldFound,rfl,rfl,?_,?_⟩
    · intro name ne
      change old.entries[name]? = (old.entries.insert Llama2c.ckptName (.known 7))[name]?
      simp [Std.TreeMap.getElem?_insert, Ne.symm ne]
    · intro entry eq
      change (old.entries.insert Llama2c.ckptName (.known 7))[Llama2c.ckptName]? = some entry at eq
      rw [Std.TreeMap.getElem?_insert_self] at eq
      exact (Option.some.inj eq).symm
  · intro id contents ne found page hp off lt
    apply (backing page _ off lt).symm
    apply List.mem_flatMap.mpr
    refine ⟨(id,contents),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_,hp⟩
    rw [tree]
    change (fs.contents.insert 7 (FileContents.known 0 {}))[id]? = some contents
    simpa [Std.TreeMap.getElem?_insert,Ne.symm ne] using found

end ProvableZdr.Gate.Proof.Files
