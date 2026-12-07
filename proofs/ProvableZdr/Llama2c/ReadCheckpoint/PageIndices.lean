import ProvableZdr.Llama2c.ReadCheckpoint.LaunchPages

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM

private theorem countBound (xs : List Nat) (s : Std.TreeSet Nat) :
    (xs.foldl (·.insert ·) s).size ≤ s.size+xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    have step := ih (s.insert a)
    rw [Std.TreeSet.size_insert] at step
    simp only [List.foldl_cons,List.length_cons]
    split at step <;> omega

private theorem distinctOfCount (xs : List Nat) (s : Std.TreeSet Nat)
    (count : (xs.foldl (·.insert ·) s).size = s.size+xs.length) :
    xs.Nodup ∧ ∀ a∈xs, a∉s := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,List.length_cons] at count
    have size := countBound xs (s.insert a)
    have absent : a∉s := by
      intro inside
      simp [Std.TreeSet.size_insert,inside] at size
      omega
    have increase := Std.TreeSet.size_insert (t:=s) (k:=a)
    simp [absent] at increase
    obtain ⟨nd,gap⟩ := ih (s.insert a) (by omega)
    refine ⟨List.nodup_cons.mpr ⟨fun ha => (gap a ha) (by simp),nd⟩,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|tail
    · exact absent
    · exact fun old => gap b tail (by simp [old])

private theorem entryUnique {entries : List (Nat×Nat)} (nd : (entries.map Prod.snd).Nodup)
    {i j page : Nat} (left : (i,page)∈entries) (right : (j,page)∈entries) : i=j := by
  induction entries with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp left with rfl|l <;> rcases List.mem_cons.mp right with eq|r
    · exact (congrArg Prod.fst eq).symm
    · exact (miss (List.mem_map.mpr ⟨_,r,rfl⟩)).elim
    · subst x
      exact (miss (List.mem_map.mpr ⟨_,l,rfl⟩)).elim
    · exact ih rest l r

/-- The loader rejects a backing page shared by two inherited file positions.
    Decode that check for the index table of any inode at the checkpoint call. -/
theorem pageIndicesOfLoaded {elf : Prelude.Bytes.Chunked} {initial tid launch input}
    (h : LinuxUserPrelude.LoadedWith Spec.P elf input launch initial tid)
    {k : KernelData} (fs : k.fileSystem=initial.external.fileSystem) {file n pages}
    (contents : k.fileSystem.contents.get? file=some (.known n pages)) :
    ∀ i j pg, pages.get? i=some pg → pages.get? j=some pg → i=j := by
  obtain ⟨program,choice,_,_,loaded⟩ := h
  -- Whatever interpreter the loader opens, the launch passed its checks.
  obtain ⟨interpreter,ok⟩ := failure_of_load loaded
  have early : (layout program input launch choice).launchFailure program input launch = none := by
    unfold Loader.failure Layout.failure at ok
    cases e : (layout program input launch choice).launchFailure program input launch with
    | none => rfl
    | some r => rw [e] at ok; cases ok
  unfold Layout.launchFailure at early
  simp only [List.findSome?_eq_none_iff,List.mem_cons,List.mem_nil_iff,or_false,id_eq,forall_eq_or_imp,forall_eq] at early
  have inherited := early.2.2.1
  unfold inheritedFailure at inherited
  simp only [List.findSome?_eq_none_iff,List.mem_cons,List.mem_nil_iff,or_false,id_eq,forall_eq_or_imp,forall_eq] at inherited
  have check := inherited.2.2.1
  let all := launch.inherited.fileSystem.pages
  change failsIf ((all.foldl (·.insert ·) (∅ : Std.TreeSet Nat)).size != all.length) _=none at check
  have count : (all.foldl (·.insert ·) (∅ : Std.TreeSet Nat)).size=all.length := by
    simpa [failsIf] using check
  have unique := (distinctOfCount all ∅ (by simpa using count)).1
  obtain ⟨_,built⟩ := load_eq_build program input launch choice tid loaded
  rw [fs,built] at contents
  have member : (file,FileContents.known n pages)∈launch.inherited.fileSystem.contents.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr contents
  have perFile := (List.pairwise_flatMap.mp unique).1 _ member
  intro i j pg hi hj
  exact entryUnique perFile (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hi)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hj)

theorem launchPageIndices {elf initial tid launch input body sys user tty ckpt tok}
    (h : Spec.Llama2c.L2LaunchFor elf initial tid launch input body sys user tty ckpt tok)
    {k : KernelData} (fs : k.fileSystem=initial.external.fileSystem) {file n pages}
    (contents : k.fileSystem.contents.get? file=some (.known n pages)) :
    ∀ i j pg, pages.get? i=some pg → pages.get? j=some pg → i=j :=
  pageIndicesOfLoaded h.loaded fs contents

end ProvableZdr.Llama2c.ReadCheckpoint
