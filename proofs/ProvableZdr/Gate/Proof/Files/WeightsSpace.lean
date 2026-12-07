import ProvableZdr.Gate.Proof.Files.History

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

/-- Number of bytes in the release checkpoint, including its header. -/
abbrev weightsBytes : Nat := Llama2c.ckptLen

/-- The fixed inodes have exactly the page maps supplied by the release root. -/
def BootFileContents (fs : FileSystem) : Prop := ∀ id, id ≠ 7 →
  fs.contents.get? id = (bootRoot gateElf 0).tree.contents.get? id

theorem boot_file_contents_of_history {h s} (reached : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) : BootFileContents s.external.fileSystem := by
  induction reached with
  | boot _ loaded => rw [(boot_files loaded).1]; intro _ _; rfl
  | @snoc pre before d after es _ _ ih =>
    have prior := ih (fun e member => files e (List.mem_append_left _ member))
    have last := (files ⟨before,d,after,es⟩ (by simp)).2.2.2.2.2.2.1
    exact fun id ne => (last id ne).symm.trans (prior id ne)

/-- A sparse file has at most one entry per possible logical page index, even
if two entries happen to name the same physical backing page. -/
theorem pages_le_of_indices {pages : Std.TreeMap Nat BackingStore.PageId} {size bound : Nat}
    (inside : ∀ i ∈ pages.keys, i < bound) : (FileContents.known size pages).pages.length ≤ bound := by
  have total := pages.nodup_keys.length_le_of_subset (l₂ := List.range bound)
    (fun {i} hi => List.mem_range.mpr (inside i hi))
  simpa only [FileContents.pages,List.length_map,Std.TreeMap.length_toList,Std.TreeMap.length_keys,
    List.length_range] using total

private theorem boot_map_size (first n : Nat) : (Llama2c.pageMap first n).size ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold Llama2c.pageMap
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact Nat.le_trans Std.TreeMap.size_insert_le (Nat.succ_le_succ ih)

private abbrev charge (fs : FileSystem) : Nat :=
  fs.contents.toList.foldl (fun n x => n + x.2.pages.length * BackingStore.pageSize) 0

private theorem boot_charge : charge (bootRoot gateElf 0).tree ≤ 909312 := by
  let g := BackingStore.pageCount gateElf.size
  let e := BackingStore.pageCount engineElf.size
  let t := BackingStore.pageCount Llama2c.tokBytes.size
  let m := BackingStore.pageCount marker.size
  change 0 + ((Llama2c.pageMap 0 g).toList.map Prod.snd).length * 4096 +
    ((Llama2c.pageMap (0+g) e).toList.map Prod.snd).length * 4096 +
    ((Llama2c.pageMap (0+g+e) t).toList.map Prod.snd).length * 4096 +
    ((Llama2c.pageMap (0+g+e+t) m).toList.map Prod.snd).length * 4096 ≤ _
  simp only [List.length_map,Std.TreeMap.length_toList]
  have a := boot_map_size 0 g
  have b := boot_map_size (0+g) e
  have c := boot_map_size (0+g+e) t
  have d := boot_map_size (0+g+e+t) m
  have fixed : g + e + t + m = 222 := by rfl
  omega

/-- Compute the frozen root accounting with a sparse model file. The four boot
files occupy at most 222 pages, separately from the checkpoint. -/
theorem weights_root_capacity {fs : FileSystem} (fixed : BootFileContents fs)
    (count : ∀ c, fs.contents.get? 7 = some c → c.pages.length ≤ BackingStore.pageCount weightsBytes) :
    charge fs ≤ rootCapacityBytes := by
  let boot := (bootRoot gateElf 0).tree
  have absent : boot.contents.get? 7 = none := rfl
  cases found : fs.contents.get? 7 with
  | none =>
    have same : fs.contents.toList = boot.contents.toList := by
      apply Std.TreeMap.Equiv.toList_eq
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro i
      by_cases atModel : i = 7
      · subst i; exact found.trans absent.symm
      · exact fixed i atModel
    unfold charge
    rw [same]
    exact Nat.le_trans boot_charge (by decide)
  | some c =>
    have same : fs.contents.toList = (boot.contents.insert 7 c).toList := by
      apply Std.TreeMap.Equiv.toList_eq
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro i
      by_cases atModel : i = 7
      · subst i; simpa using found
      · simpa [Std.TreeMap.getElem?_insert, Ne.symm atModel] using fixed i atModel
    let bytes := fun (p : FileId × FileContents) => p.2.pages.length * BackingStore.pageSize
    have weigh (xs : List (FileId × FileContents)) :
        (xs.map bytes).sum = xs.foldl (fun n p => n + bytes p) 0 := by
      rw [List.sum_eq_foldl_nat,List.foldl_map]
    have noModel : boot.contents.toList.filter (fun p => decide (¬ (7 == p.1) = true)) = boot.contents.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨id,content⟩ mem
      have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      have ne : 7 ≠ id := by rintro rfl; rw [show boot.contents[7]? = none from absent] at lookup; contradiction
      simpa using ne
    change fs.contents.toList.foldl (fun n p => n + bytes p) 0 ≤ _
    rw [same,← weigh]
    have perm := (Std.TreeMap.toList_insert_perm (t := boot.contents) (k := 7) (v := c)).map bytes
    rw [perm.sum_nat,noModel,List.map_cons,List.sum_cons,weigh]
    have model := count c found
    change c.pages.length ≤ 1748133 at model
    change c.pages.length * 4096 + charge boot ≤ 7516192768
    have fixedBound : charge boot ≤ 909312 := boot_charge
    omega

end ProvableZdr.Gate.Proof.Files
