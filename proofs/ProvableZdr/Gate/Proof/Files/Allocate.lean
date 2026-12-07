import ProvableZdr.Gate.Proof.Files.TreeHistory

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem insertedKeys {α} {old : Std.TreeMap Nat α compare} {n : Nat} (v : α)
    (bounded : ∀ k ∈ old.keys, k < n) :
    ∀ k ∈ (old.insert n v).keys, k < n + 1 := by
  intro k member
  by_cases eq : k = n
  · omega
  have mem : k ∈ old := by
    simpa [Std.TreeMap.mem_keys,Ne.symm eq] using member
  exact Nat.lt_succ_of_lt (bounded k (Std.TreeMap.mem_keys.mpr mem))

theorem BoundedTree.createRegular {fs n} (old : BoundedTree n fs) (parent name md) :
    BoundedTree (n + 1) (fs.createRegular parent name md n) := by
  refine ⟨insertedKeys _ old.contents,insertedKeys _ old.metaKeys,?_⟩
  rintro ⟨id,d⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (fs.directories.modify parent (·.insert name n))[id]? = some d at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · rename_i cmp
    have eq : parent = id := Std.LawfulEqCmp.eq_of_compare cmp
    subst parent
    cases was : fs.directories[id]? with
    | none => rw [was] at found; contradiction
    | some prior =>
      rw [was] at found
      cases found
      obtain ⟨key,up,entries⟩ := old.dirs (id,prior) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
      refine ⟨Nat.lt_succ_of_lt key,Nat.lt_succ_of_lt up,?_⟩
      rintro ⟨path,entry⟩ member i target
      have linked := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
      change (prior.entries.insert name (.known n))[path]? = some entry at linked
      rw [Std.TreeMap.getElem?_insert] at linked
      split at linked
      · cases linked; cases target; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (entries (path,entry) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr linked) i target)
  · exact (old.mono (Nat.le_succ n)).dirs (id,d) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

theorem BoundedReferences.mono {k a b} (old : BoundedReferences a k) (le : a ≤ b) : BoundedReferences b k := by
  refine ⟨old.tree.mono le,fun p hp => Nat.lt_of_lt_of_le (old.cwd p hp) le,?_,?_,
    fun p hp i hi => Nat.lt_of_lt_of_le (old.execs p hp i hi) le⟩
  · intro p hp
    have h := old.opened p hp
    cases t : p.2.target <;> simp only [t] at h ⊢ <;> first | trivial | exact Nat.lt_of_lt_of_le h le | exact fun i e => Nat.lt_of_lt_of_le (h i e) le
  · intro p hp
    obtain ⟨exe,interp,regions⟩ := old.spaces p hp
    refine ⟨fun i hi => Nat.lt_of_lt_of_le (exe i hi) le,fun i hi => Nat.lt_of_lt_of_le (interp i hi) le,?_⟩
    intro r hr
    have h := regions r hr
    cases t : r.2.kind <;> simp only [t] at h ⊢ <;> first | trivial | exact Nat.lt_of_lt_of_le h le

theorem BoundedReferences.install {k n} (prior : BoundedReferences n k) (table fd f clo)
    (admissible : match f.target with
      | .file i => i < n | .driver d => ∀ i, d.node? = some i → i < n | _ => True) :
    BoundedReferences n (k.installOpenFile table fd f clo) := by
  refine ⟨prior.tree,prior.cwd,?_,prior.spaces,prior.execs⟩
  rintro ⟨id,file⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.openFiles.openFiles.insert k.freshOpenFile f)[id]? = some file at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact admissible
  · exact prior.opened (id,file) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

private theorem creation {k} (prior : BoundedReferences k.fileSystem.nextFile k) (parent name md) :
    let tree := k.fileSystem.createRegular parent name md k.freshFile
    BoundedReferences tree.nextFile {k with fileSystem := tree} := by
  dsimp only
  rw [prior.fresh]
  have wide := prior.mono (Nat.le_succ k.fileSystem.nextFile)
  exact ⟨prior.tree.createRegular _ _ _,wide.cwd,wide.opened,wide.spaces,wide.execs⟩

local macro "notExisting" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.Open `ProvableZdr.Gate.Proof.Files.create_not_existing))

end ProvableZdr.Gate.Proof.Files
