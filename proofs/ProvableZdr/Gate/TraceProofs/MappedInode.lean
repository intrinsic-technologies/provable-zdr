import ProvableZdr.Gate.TraceProofs.PrefixReplies
import LinuxUserProofs.Process.FileMmapPair
import LinuxUserProofs.Step.Execution

/-! Identify the inode of a successful file mapping from the next solo prefix. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser LinuxUser.Syscalls.Memory

private theorem fillHoles_spaces (k : KernelData) (file : FileId) (indices : List Nat) :
    (k.fillHoles file indices).spaces = k.spaces := by
  induction indices generalizing k with
  | nil => rfl
  | cons i rest ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    change (KernelData.fillHoles _ file rest).spaces = _
    rw [ih]
    split <;> first | rfl | split <;> rfl

/-- Synchronizing file-backed PTEs preserves each region table, including when
the sync fills holes in the file and allocates new backing pages. -/
private theorem sync_regions {k : KernelData} {id a} (row : k.space? id = some a) (file : FileId) :
    ((k.syncFile file).space? id).map AddressSpace.regions = some a.regions := by
  have present : k.spaces[id]? = some a := row
  simp only [KernelData.syncFile]
  split
  · rw [row]; rfl
  · split <;> simp only [KernelData.space?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,
      fillHoles_spaces,present,Option.map_some]

/-- The mmap installer inserts the requested file at the first page and
synchronizes its backing without dropping the region. -/
theorem installed_file_region {k : KernelData} {id a} (row : k.space? id = some a)
    (args : Mmap.Arguments) (file : FileId) (address : Nat) (mayWrite : Bool)
    (nonempty : Range.pageCount args.length ≠ 0) :
    let u := Mmap.mapFilePages k id args file address mayWrite ⟨0,Nat.zero_le _⟩
    ∃ sp region, u.space? id = some sp ∧ sp.regions.get? (address / BackingStore.pageSize) = some region ∧
      region.kind.filePage? = some ⟨file,args.offset.toNat / BackingStore.pageSize⟩ := by
  let start := address / BackingStore.pageSize
  let region : AddressSpace.Region := {
    pageCount := Range.pageCount args.length, permissions := args.permissions
    kind := Mmap.fileKind args mayWrite ⟨file,args.offset.toNat / BackingStore.pageSize⟩ }
  let install (space : AddressSpace) := space.mapRegion start region fun _ => {backing := none}
  let prepared := k.modifySpace id install
  have beforeSync : prepared.space? id = some (install a) := by
    unfold prepared
    rw [LinuxUserProofs.Execution.modifySpace_self,row]; rfl
  have synced := sync_regions beforeSync file
  cases present : ((prepared.syncFile file).space? id) with
  | none => simp [present] at synced
  | some sp =>
    have same : sp.regions = (install a).regions := Option.some.inj (by simpa only [present,Option.map_some] using synced)
    refine ⟨sp,region,?_,?_,?_⟩
    · simpa only [Mmap.mapFilePages,Nat.zero_mul,KernelData.copyFilePages,↓reduceIte] using present
    · change sp.regions.get? start = some region
      rw [same]
      have count : region.pageCount ≠ 0 := nonempty
      simp [install,AddressSpace.mapRegion,count]
    · change (Mmap.fileKind args mayWrite _).filePage? = _
      unfold Mmap.fileKind
      split <;> rfl

/-- Any admitted nonempty file mmap in the solo run installs the checkpoint
inode. In particular a numeric fd reused for the tokenizer cannot succeed. -/
theorem file_of_solo_mmap {loaded s next tid ports history decision events args file address mayWrite k task id space}
    (safe : Llama2c.PrefixSafe loaded tid ports) (before : AdmittedEdges loaded history s)
    (live : ∀ edge ∈ history, Ladder.exitStatus? edge.events = none)
    (step : Engine.step P s decision = .next next events) (taskAt : next.external.task? tid = some task)
    (source : KernelData.space? k id = some space) (nonempty : Range.pageCount args.length ≠ 0)
    (installed : next.external.space? task.space =
      (Mmap.mapFilePages k id args file address mayWrite ⟨0,Nat.zero_le _⟩).space? id) : file = ports.model := by
  obtain ⟨sp,region,found,regionAt,page⟩ := installed_file_region source args file address mayWrite nonempty
  have mapped := ((safe_after_decision safe before live step).mapped task sp taskAt (installed.trans found)).1
  exact (mapped _ region _ regionAt page).2.1

end ProvableZdr.Gate.FrameProofs
