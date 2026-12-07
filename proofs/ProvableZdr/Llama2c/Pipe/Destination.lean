import ProvableZdr.Llama2c.Pipe.Range
import ProvableZdr.Llama2c.Pipe.Reply
import LinuxUserProofs.Memory.Regions

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserProofs.VM Spec Spec.Llama2c

/-- In the frozen mapping invariant, every file region in the caller's selected
space is read-only. A writable destination cannot trigger a private file copy. -/
theorem noFile_of_writable {l : Composition.Launch} {s : KernelState} {task : Task} {sp : AddressSpace}
    {a n : Nat} (safe : Safe l.initial s l.tid l.ports)
    (found : s.external.task? l.tid = some task) (space : s.external.space? task.space = some sp)
    (full : sp.accessiblePrefix s.external.backing .write a n = n) (pos : 0 < n) :
    NoFilePages sp a n := by
  intro page lo hi m mapped
  let p := max a (page*BackingStore.pageSize)
  have atPage : p / BackingStore.pageSize = page := by
    simp only [p, BackingStore.pageSize] at *; omega
  have inRange : p < a+n := by simp only [p, BackingStore.pageSize] at *; omega
  obtain ⟨_, atP, permitted, _⟩ := copyPage_of_full full (Nat.le_max_left ..) inRange
  rw [AddressSpace.mappingAt?, atPage, mapped, Option.some.injEq] at atP
  subst_vars
  unfold AddressSpace.mapping? at mapped
  cases data : sp.pages.get? page with
  | none => simp only [data, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at mapped
  | some d =>
    cases regionAt : sp.region? page with
    | none => simp only [data, regionAt, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at mapped
    | some pair =>
      obtain ⟨start, region⟩ := pair
      simp only [data, regionAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at mapped
      subst_vars
      have get : sp.regions.get? start = some region := by
        unfold AddressSpace.region? at regionAt
        rw [LinuxUserProofs.Memory.Regions.getEntryLE?_eq_findRev?, List.findRev?_eq_find?_reverse] at regionAt
        obtain ⟨h, _⟩ := Option.filter_eq_some_iff.mp regionAt
        rw [Std.TreeMap.get?_eq_getElem?, ← Std.TreeMap.mem_toList_iff_getElem?_eq_some]
        simpa using List.mem_of_find?_eq_some h
      have writable : region.permissions.write = true :=
        (Bool.and_eq_true_iff.mp permitted).1
      have file (fp : AddressSpace.FilePage) := (safe.mapped task sp found space).1 start region fp get
      cases backing : d.backing <;> cases fs : d.fileState <;> cases kind : region.kind <;> simp [AddressSpace.Mapping.showsFile, AddressSpace.Region.mapping,
        AddressSpace.BackingKind.advance, kind, backing, fs]
      all_goals
        rename_i fp
        have denied := (file fp (by simp [kind, AddressSpace.BackingKind.filePage?])).2.2.1
        simp [writable] at denied

end ProvableZdr.Llama2c.Pipe
