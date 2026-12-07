import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecSettings
import ProvableZdr.Gate.Proof.Files.WeightsInjective
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ProcessCpu

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Sub.ExecIsolation

/-- Every checkpoint page is beyond the four immutable boot files. -/
def ModelPagesAfterBoot (k : KernelData) : Prop :=
  ∀ c, k.fileSystem.contents.get? 7 = some c → ∀ p ∈ c.pages, 222 ≤ p

private abbrev bootFs := (bootRoot gateElf 0).tree

private theorem pageOrder {fs : FileSystem} (fixed : Files.BootFileContents fs) :
    fs.pages.Perm (((fs.contents.get? 7).toList.flatMap FileContents.pages) ++ bootFs.pages) := by
  have missing : bootFs.contents.get? 7 = none := rfl
  cases found : fs.contents.get? 7 with
  | none =>
    have same : fs.contents.toList = bootFs.contents.toList := by
      apply Std.TreeMap.Equiv.toList_eq
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro i
      by_cases eq : i = 7
      · subst i; exact found.trans missing.symm
      · exact fixed i eq
    simp only [FileSystem.pages,same,Option.toList_none,List.flatMap_nil,List.nil_append]
    exact List.Perm.refl _
  | some c =>
    have same : fs.contents.toList = (bootFs.contents.insert 7 c).toList := by
      apply Std.TreeMap.Equiv.toList_eq
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro i
      by_cases eq : i = 7
      · subst i; simpa using found
      · simpa [Std.TreeMap.getElem?_insert,Ne.symm eq] using fixed i eq
    have noModel : bootFs.contents.toList.filter (fun pair => decide (¬ (7 == pair.1) = true)) =
        bootFs.contents.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨id,fc⟩ mem
      have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      have ne : 7 ≠ id := by rintro rfl; rw [show bootFs.contents[7]? = none from missing] at hit; contradiction
      simpa using ne
    have perm := (Std.TreeMap.toList_insert_perm (t := bootFs.contents) (k := 7) (v := c)).flatMap_right
      (fun pair => pair.2.pages)
    rw [noModel] at perm
    simpa [FileSystem.pages,same] using perm

private theorem contentsUnique {k : KernelData} {size pages}
    (layout : VM.FilePageLayout k.backing pages) : (FileContents.known size pages).pages.Nodup := by
  change (pages.toList.map Prod.snd).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ pages.distinct_keys_toList
  rintro ⟨i,p⟩ ⟨j,q⟩ left right apart rfl
  have eq := layout.unique (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp left)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp right)
  subst j
  exact apart (by simp)

theorem inheritedPages {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (floor : ModelPagesAfterBoot s.external) :
    s.external.fileSystem.pages.all s.external.backing.allocated = true ∧ s.external.fileSystem.pages.Nodup := by
  have order := pageOrder (Files.boot_file_contents_of_history inv.reached (fun e mem => (inv.edges e mem).files))
  have root : bootFs.pages.Nodup := by decide +kernel
  have cursor := Files.reached_weights_cursor inv
  let model := (s.external.fileSystem.contents.get? 7).toList.flatMap FileContents.pages
  have valid (c : FileContents) (present : s.external.fileSystem.contents.get? 7 = some c) :
      c.pages.Nodup ∧ ∀ p ∈ c.pages, p < s.external.backing.nextPage := by
    cases c with
    | unknown _ => exact ⟨List.nodup_nil,by simp [FileContents.pages]⟩
    | known n ps =>
      have ly := (src.machine.file7.vm n ps present).layout
      refine ⟨contentsUnique ly,?_⟩
      intro p mem
      obtain ⟨⟨i,q⟩,row,rfl⟩ := List.mem_map.mp mem
      exact ly.allocated (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row)
  have modelFacts : model.Nodup ∧ ∀ p ∈ model, 222 ≤ p ∧ p < s.external.backing.nextPage := by
    cases found : s.external.fileSystem.contents.get? 7 with
    | none => rw [show model = [] by unfold model; rw [found]; rfl]; simp
    | some c =>
      rw [show model = c.pages by unfold model; rw [found]; simp]
      exact And.intro (valid c found).1
        (fun p mem => And.intro (floor c found p mem) ((valid c found).2 p mem))
  constructor
  · apply List.all_eq_true.mpr
    intro p mem
    apply decide_eq_true
    rcases List.mem_append.mp (order.mem_iff.mp mem) with localPage | boot
    · exact (modelFacts.2 _ localPage).2
    · exact Nat.lt_of_lt_of_le (Files.boot_page_lt boot) cursor
  · apply order.symm.nodup
    refine List.nodup_append.mpr ⟨modelFacts.1,root,?_⟩
    rintro a ha b hb rfl
    exact Nat.not_le_of_gt (Files.boot_page_lt hb) (modelFacts.2 _ ha).1

/-- The inherited-state check in the native exec launch reads the pages of the
live filesystem and the caller's limits. Its other fields satisfy the installed loader's
requirements. lean-x86 adds the `RLIMIT_CPU` check (`cpuLimitGap`), which the caller's
process-table entry passes (`ProcessCpu.of_source`). -/
theorem inheritedAccepted {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (floor : ModelPagesAfterBoot s.external) (minor : Nat) (t : Task) (proc : Process)
    (present : s.external.process? t.process = some proc) :
    Loader.inheritedFailure (execLaunch s.external (loaderConfig minor) t proc).inherited = none := by
  obtain ⟨allocated,unique⟩ := inheritedPages inv src floor
  have cpu := ProcessCpu.of_source inv src _ _ present
  have finite : ((proc.limits.limit RLIMIT_CPU).toOption.any (·.soft != RLIM_INFINITY)) = false := by
    change (proc.limits.get? RLIMIT_CPU).any (·.soft != RLIM_INFINITY) = false
    cases found : proc.limits.get? RLIMIT_CPU with
    | none => rfl
    | some l => simp [cpu l found]
  rw [Loader.inheritedFailure,List.findSome?_eq_none_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false,id,forall_eq_or_imp,forall_eq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | rfl
    | (change Loader.failsIf (!s.external.fileSystem.pages.all s.external.backing.allocated) _ = none
       rw [allocated]; rfl)
    | (change Loader.failsIf ((s.external.fileSystem.pages.foldl (·.insert ·) (∅ : Std.TreeSet Nat)).size !=
        s.external.fileSystem.pages.length) _ = none
       rw [Llama2c.Deploy.count_unique _ unique,bne_self_eq_false]; rfl)
    | (change Loader.failsIf ((proc.limits.limit RLIMIT_CPU).toOption.any (·.soft != RLIM_INFINITY)) _ = none
       rw [finite]; rfl)

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
