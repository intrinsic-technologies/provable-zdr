import ProvableZdr.Gate.Proof.Files.MetadataOpen
import ProvableZdr.Gate.Proof.Files.WriteMetadata

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem cursor_le_fresh (k : KernelData) : k.fileSystem.nextFile ≤ k.freshFile := by
  let used := k.fileIdsInUse
  let go := (privconst% LinuxUser.KernelState LinuxUser.KernelData.nextUnused.go) used
  have bound (fuel n : Nat) : n ≤ go fuel n := by
    induction fuel generalizing n with
    | zero => exact Nat.le_refl _
    | succ fuel ih =>
      change n ≤ if used.contains n then go fuel (n+1) else n
      split <;> first | exact Nat.le_trans (Nat.le_succ _) (ih _) | exact Nat.le_refl _
  exact bound used.size _

private theorem truncated_lookup (k : KernelData) (ro : modelReadOnly k) (file size cred) :
    (k.truncateFile file size cred).fileSystem.metadata.get? 7 = k.fileSystem.metadata.get? 7 := by
  have table : (k.truncateFileContents file size).fileSystem.metadata = k.fileSystem.metadata := by
    unfold KernelData.truncateFileContents
    split <;> first | rfl | exact (privconst% ProvableZdr.Gate.Contracts.Launch.ModelMetadata
      ProvableZdr.Gate.Proof.Files.sync_metadata) _ _
  unfold KernelData.truncateFile
  split
  · rfl
  · let inner := k.truncateFileContents file size
    have ro' : modelReadOnly inner := fun md present => ro md (by rwa [table] at present)
    have unchanged := remove_file_privileges_model_lookup ro' file cred
    exact unchanged.trans (congrArg (fun m => Std.TreeMap.get? m 7) table)

/-- An open can change inode 7's metadata at mode 0444 only by allocating
a new file. Allocation strictly advances the model's own cursor. -/
theorem open_changes_model_only_on_alloc {k rs req} (ro : modelReadOnly k) (choice : Open.Choice k rs req) :
    let fs := (Open.effect k rs req choice).kernel.fileSystem
    fs.metadata.get? 7 = k.fileSystem.metadata.get? 7 ∨ k.fileSystem.nextFile < fs.nextFile := by
  cases choice with
  | created => exact .inr (Nat.lt_succ_of_le (cursor_le_fresh _))
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨rfl,_⟩ := (privconst% ProvableZdr.Gate.Proof.Files.OpenReferences
      ProvableZdr.Gate.Proof.Files.opened_source) got
    apply Or.inl
    simp only [Open.effect]
    rw [truncate_on_open_eq]
    split <;> first | rfl | exact truncated_lookup _ ro _ _ _
  | failed _ why =>
    cases why <;> try exact .inl rfl
    case createdAfterLookup => exact .inr (Nat.lt_succ_of_le (cursor_le_fresh _))
    case truncation stage =>
      cases stage <;> try exact .inl rfl
      apply Or.inl
      change (k.truncateFileContents _ 0).fileSystem.metadata.get? 7 = _
      unfold KernelData.truncateFileContents
      split <;> first | rfl |
        exact congrArg (fun m => Std.TreeMap.get? m 7)
          ((privconst% ProvableZdr.Gate.Contracts.Launch.ModelMetadata ProvableZdr.Gate.Proof.Files.sync_metadata) _ _)

/-- A child open keeps the launch lookups at its actual post-state once the
return bookkeeping has framed its filesystem. The allocator alternative of
OnlyModelFile belongs exclusively to PID 1. -/
theorem metadata_child_open {e : Edge} {c : Call} {answers cpu result}
    (file : OnlyModelFile e) (ro : modelReadOnly e.before.external) (call : e.call = some c)
    (child : c.tid ≠ pid1) (dispatch : Syscalls.execute e.before.external 2 c.args answers cpu = .ok result)
    (completion : e.after.external.fileSystem = result.kernel.fileSystem) : LaunchMetadataEdge e := by
  obtain ⟨inner,rs,choice,entry,effect⟩ := open_dispatch_effect dispatch
  have ro' : modelReadOnly inner := fun md present => ro md (by rwa [entry] at present)
  have same : e.after.external.fileSystem.nextFile = e.before.external.fileSystem.nextFile := by
    rcases file.2.2.1 with same | ⟨_,_,parent⟩
    · exact same
    · exact (child (Option.some.inj ((actor_of_call call).symm.trans parent))).elim
  apply LaunchMetadataEdge.unchanged
  intro id track
  by_cases model : id = 7
  · subst id
    rcases open_changes_model_only_on_alloc ro' choice with kept | moved
    · rw [completion,effect,← entry]
      exact kept
    · rw [← effect,← completion,entry,same] at moved
      exact (Nat.lt_irrefl _ moved).elim
  · exact (file.2.2.2.2.2.1 id model).symm

end ProvableZdr.Gate.Proof.Files
