import ProvableZdr.Gate.Proof.Machine.ParentBss
import LinuxUserProofs.Process.MappingFrame
import ProvableZdr.Gate.Proof.Files.PrivateCopy
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Ownership
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import LinuxUserProofs.Step.Execution

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- Select mappings by the actual inode-7 cache byte they name, including the
allocated pages wholly beyond EOF. -/
def AtTail (P : Tid → AddressSpace.Mapping → Prop) (k : KernelData) : Prop :=
  ∀ size pages, k.fileSystem.contents.get? 7 = some (.known size pages) →
    ∀ {q pb}, size ≤ q → pages[q / BackingStore.pageSize]? = some pb →
    ∀ {tid task sp}, k.task? tid = some task → k.space? task.space = some sp →
    ∀ {a m}, sp.mappingAt? a = some m → a % BackingStore.pageSize = q % BackingStore.pageSize →
      m.backing = some pb → P tid m

def Excluded := AtTail (fun _ m => m.pagePermissions.write ≠ true)

private theorem scan_clear (sp : AddressSpace) {p count atPage : Nat}
    (clear : AddressSpace.showsFileIn.go sp p count = false) (low : p ≤ atPage) (high : atPage < p + count) :
    (sp.mapping? atPage).any (·.showsFile) = false := by
  induction count generalizing p with
  | zero => omega
  | succ n ih =>
    simp only [AddressSpace.showsFileIn.go,Bool.or_eq_false_iff] at clear
    by_cases same : p = atPage
    · exact same ▸ clear.1
    · apply ih clear.2 <;> omega

private theorem direct_write {m : AddressSpace.Mapping} {p : Nat} (present : m.backing = some p)
    (allowed : m.permissions.write = true) (direct : m.showsFile = false) : m.pagePermissions.write = true := by
  cases kind : m.kind <;> cases state : m.fileState <;>
    simp_all [AddressSpace.Mapping.pagePermissions,AddressSpace.Mapping.showsFile]

/-- A successful writeBytes has checked the complete VMA range and rejected
every page still showing its private file. This allows the hypothesis to use
the effective page permission even after mprotect grants a VMA write access. -/
theorem written_byte {sp : AddressSpace} {before after_ : BackingStore} {a bytes pb off}
    (inside : off < BackingStore.pageSize)
    (away : ∀ i < bytes.length, ∀ m, sp.mappingAt? (a+i) = some m →
      (a+i) % BackingStore.pageSize = off → m.pagePermissions.write = true → m.backing ≠ some pb)
    (written : sp.writeBytes before a bytes = some after_) : after_.read pb off = before.read pb off := by
  unfold AddressSpace.writeBytes at written
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at written
  obtain ⟨_,checked,rfl⟩ := written
  have ok : (sp.accessiblePrefix before .write a bytes.length == bytes.length && !sp.showsFileIn a bytes.length) = true := by
    by_cases good : (sp.accessiblePrefix before .write a bytes.length == bytes.length && !sp.showsFileIn a bytes.length) = true
    · exact good
    · simp [guard,good] at checked
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  apply List.foldlRecOn (motive := fun b : BackingStore => b.read pb off = before.read pb off) _ _ rfl
  rintro prev old ⟨byte,i⟩ mem
  have hi : i < bytes.length := (List.mem_zipIdx' mem).1
  obtain ⟨m,look,allow⟩ := (privconst% ProvableZdr.Gate.Proof.Files.PrivateCopy ProvableZdr.Gate.Proof.Files.writable_of_prefix)
    sp before a bytes.length (a+i) ok.1 ⟨by omega,by omega⟩
  cases back : m.backing with
  | none => simpa [AddressSpace.writeByte,AddressSpace.resolve,look,back] using old
  | some page =>
    have clear : AddressSpace.showsFileIn.go sp (a / BackingStore.pageSize) (BackingStore.pagesSpanned a bytes.length) = false := by
      simpa [AddressSpace.showsFileIn,show bytes.length ≠ 0 by omega] using ok.2
    have low := Nat.div_le_div_right (c := BackingStore.pageSize) (show a ≤ a+i by omega)
    have up := Nat.div_le_div_right (c := BackingStore.pageSize) (show a+i ≤ a+bytes.length-1 by omega)
    have clean := scan_clear (atPage := (a+i) / BackingStore.pageSize) sp clear low (by unfold BackingStore.pagesSpanned; omega)
    change (sp.mappingAt? (a+i)).any _ = false at clean
    rw [look,Option.any_some] at clean
    by_cases eq : (a+i) % BackingStore.pageSize = off
    · have different : page ≠ pb := fun h => away i hi m look eq (direct_write back allow clean) (h ▸ back)
      simpa [AddressSpace.writeByte,AddressSpace.resolve,look,back,
        Memory.read_write _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) inside,different] using old
    · simpa [AddressSpace.writeByte,AddressSpace.resolve,look,back,
        Memory.read_write _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) inside,eq] using old

theorem actual_store {k : KernelData} {sp a bytes after_} (alias : Excluded k)
    (current : k.currentSpace? = some sp) (write : sp.writeBytes k.backing a bytes = some after_)
    {size pages} (found : k.fileSystem.contents.get? 7 = some (.known size pages))
    {q pb} (tail : size ≤ q) (row : pages[q / BackingStore.pageSize]? = some pb) :
    after_.read pb (q % BackingStore.pageSize) = k.backing.read pb (q % BackingStore.pageSize) := by
  obtain ⟨t,here,vm⟩ := Option.bind_eq_some_iff.mp current
  obtain ⟨tid,_,atTask⟩ := Option.bind_eq_some_iff.mp here
  exact written_byte (Nat.mod_lt _ (by decide)) (fun _ _ _ hit off wr back => alias size pages found tail row atTask vm hit off back wr) write


theorem of_rows {pred} {k u : KernelData} (old : AtTail pred k)
    (fs : u.fileSystem = k.fileSystem) (spaces : u.spaces = k.spaces) (origin : TaskSpaceOrigins k u) :
    AtTail pred u := by
  intro size pages file q pb tail cell tid t sp hit vm a m mapped off allowed
  obtain ⟨b,was,same⟩ := origin _ _ hit
  exact old size pages (fs ▸ file) tail cell was (by simpa only [same,KernelData.space?,spaces] using vm)
    mapped off allowed

private theorem page_below {k : KernelData} (alloc : PageAlloc k)
    {size pages} (file : k.fileSystem.contents.get? 7 = some (.known size pages))
    {i pb : Nat} (row : pages[i]? = some pb) : pb < k.backing.nextPage := by
  apply alloc.files pb
  apply List.mem_flatMap.mpr
  refine ⟨(7, .known size pages), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr file, ?_⟩
  exact List.mem_map.mpr ⟨(i,pb), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row, rfl⟩

/-- CoW marks the faulting page as a private copy backed at the allocation
cursor, above every source cache page. Other mappings keep their original PTE. -/
theorem copy_origin {pred} {k u : KernelData} {id page}
    (old : AtTail pred k) (alloc : PageAlloc k) (copied : k.copyFilePage id page = some u) : AtTail pred u := by
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
  obtain ⟨sp,vm,⟨rep,store⟩,fixed,rfl⟩ := copied
  unfold AddressSpace.copyFilePage at fixed
  split at fixed <;> try contradiction
  rename_i before prior
  split at fixed <;> try contradiction
  rename_i source filePage backed kind state
  cases fixed
  intro size pages file q pb tail cell tid task space found atSpace a m hit offset back
  have low : pb < k.backing.nextPage := page_below alloc file cell
  by_cases changed : id = task.space
  · subst id
    rw [LinuxUserProofs.Execution.modifySpace_self] at atSpace
    change ((k.space? task.space).map _ = some space) at atSpace
    rw [vm,Option.map_some] at atSpace
    cases atSpace
    by_cases here : a / BackingStore.pageSize = page
    · unfold AddressSpace.mappingAt? AddressSpace.mapping? at hit
      rw [here] at hit
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨d, data, ⟨start,r⟩,reg,rfl⟩ := hit
      change (sp.pages.modify page (fun _ => _))[page]? = some d at data
      rw [Std.TreeMap.getElem?_modify_self] at data
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp data
      exact (Nat.ne_of_lt low (Option.some.inj back).symm).elim
    · have same : (sp.setPage page (AddressSpace.Page.ofMapping
          {before with backing := some k.backing.nextPage, fileState := .copy})).mappingAt? a = sp.mappingAt? a := by
        simp only [AddressSpace.mappingAt?,AddressSpace.mapping?,AddressSpace.setPage,AddressSpace.region?,
          Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify]
        rw [ite_eq_right (by simpa using Ne.symm here)]
      exact old size pages file tail cell found vm (same ▸ hit) offset back
  · rw [TwoProcessFrame.modifySpace_peer _ changed _] at atSpace
    exact old size pages file tail cell found atSpace hit offset back

/-- The allocation bounds and cache-page mapping origins survive every partial
sequence of copy faults and stores, including the prefix left by failStore. -/
theorem stores_origin {pred} {k u} (trace : KernelFrame.StoreEdits k u)
    (old : AtTail pred k) (alloc : PageAlloc k) : PageAlloc u ∧ AtTail pred u := by
  induction trace with
  | refl => exact ⟨alloc,old⟩
  | page copied => exact ⟨alloc.step (PageStep.copyFilePage copied alloc), copy_origin old alloc copied⟩
  | backing _ written =>
    exact ⟨alloc.step (.of_tables rfl rfl (fun _ t row => ⟨t,row,rfl⟩)
      (Nat.le_of_eq (VM.writeBytes_nextPage written).symm)),old⟩
  | trans _ _ first last => exact let mid := first old alloc; last mid.2 mid.1

/-- All existing inode-7 tail bytes survive the actual sequence of writes and
CoW repairs. Allocation at a fresh page preserves reads from the old cache. -/
theorem stores_bytes {k u} (trace : KernelFrame.StoreEdits k u) (old : Excluded k)
    (alloc : PageAlloc k) {size pages} (file : k.fileSystem.contents.get? 7 = some (.known size pages))
    {q pb} (tail : size ≤ q) (row : pages[q / BackingStore.pageSize]? = some pb) :
    u.backing.read pb (q % BackingStore.pageSize) = k.backing.read pb (q % BackingStore.pageSize) := by
  induction trace with
  | refl => rfl
  | page copied => exact BssStep.copyFilePage_read_below copied (page_below alloc file row) (Nat.mod_lt _ (by decide))
  | backing atSpace written => exact actual_store old atSpace written file tail row
  | trans first _ ih jh =>
    obtain ⟨next, origin⟩ := stores_origin first old alloc
    have fs := (Procs.MemoryFrame.of_stores first)
    cases fs
    exact (jh origin next file).trans (ih old alloc file)

end ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
