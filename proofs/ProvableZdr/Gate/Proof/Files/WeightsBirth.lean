import ProvableZdr.Gate.Proof.Files.WeightsInjective
import ProvableZdr.Gate.Proof.Files.CreateReply
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.VM.OpenFresh
import LinuxUserProofs.Memory.Regions

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The inode allocator and the open-description allocator use the same bounded search. -/
theorem fresh_file_unused (k : KernelData) : k.freshFile ∉ k.fileIdsInUse := by
  intro hit
  let used := k.fileIdsInUse
  let start := k.fileSystem.nextFile
  have scanned := (privconst% LinuxUserProofs.VM.OpenFresh LinuxUserProofs.VM.scanned) used used.size start hit
  have subset : List.range' start (used.size + 1) ⊆ used.toList := by
    intro n hn
    obtain ⟨i, lt, rfl⟩ := List.mem_range'.mp hn
    exact Std.HashSet.mem_toList.mpr (by simpa using scanned i (by omega))
  have bound := (List.nodup_range' (s := start) (n := used.size + 1)).length_le_of_subset subset
  simp [Std.HashSet.length_toList] at bound
  omega

local macro "keepFileId" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUserProofs.VM.OpenFresh `LinuxUserProofs.VM.keepFold))

local macro "collectFileId" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUserProofs.VM.OpenFresh `LinuxUserProofs.VM.hitFold))

private theorem region_file_in_use {k : KernelData} {entry : AddressSpaceId × AddressSpace}
    {region : Nat × AddressSpace.Region} {page : AddressSpace.FilePage}
    (space : entry ∈ k.spaces.toList) (inside : region ∈ entry.2.regions.toList)
    (file : region.2.kind.filePage? = some page) : page.file ∈ k.fileIdsInUse := by
  unfold KernelData.fileIdsInUse
  simp only [Std.TreeMap.foldl_eq_foldl_toList]
  refine keepFileId ?_ k.pendingExecs.toList ?_
  · intro s x mem
    generalize x.2.files = ids
    induction ids generalizing s with
    | nil => exact mem
    | cons _ _ ih => exact ih _ (Std.HashSet.mem_insert.mpr (.inr mem))
  have keeps (kind : AddressSpace.BackingKind) (s : Std.HashSet Nat) (mem : page.file ∈ s) :
      page.file ∈ (match kind with
        | .privateFile p | .sharedFile p _ => s.insert p.file
        | .privateAnonymous | .sharedAnonymous | .elfImage | .other => s) := by
    cases kind <;> first | exact mem | exact Std.HashSet.mem_insert.mpr (.inr mem)
  refine collectFileId ?_ ?_ space _
  · intro s x mem
    refine keepFileId ?_ x.2.regions.toList ?_
    · exact fun s r => keeps r.2.kind s
    cases x.2.executable <;> cases x.2.interpreter <;>
      first
        | exact mem
        | exact Std.HashSet.mem_insert.mpr (.inr mem)
        | exact Std.HashSet.mem_insert.mpr (.inr (Std.HashSet.mem_insert.mpr (.inr mem)))
  · intro s
    refine collectFileId ?_ ?_ inside _
    · exact fun s r => keeps r.2.kind s
    intro acc
    cases tag : region.2.kind <;> simp [tag,AddressSpace.BackingKind.filePage?] at file <;>
      subst_vars <;> simp

/-- No address space can already map the fresh inode, even if the kernel state
has orphan mappings or references beyond its allocation cursor. -/
theorem fresh_file_unmapped (k : KernelData) : VM.NoFileMappings k k.freshFile := by
  intro entry space pair member page named same
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  rw [LinuxUserProofs.Memory.getElem?_mappings] at found
  unfold AddressSpace.mapping? at found
  obtain ⟨data,_,selected⟩ := Option.bind_eq_some_iff.mp found
  cases region : entry.2.region? pair.1 with
  | none => simp [region] at selected
  | some reg =>
    obtain ⟨first,r⟩ := reg
    have chosen : r.mapping (pair.1-first) data = pair.2 := by simpa [region] using selected
    rw [←chosen] at named
    have inTree := (LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ region).1
    have used (p : AddressSpace.FilePage) (tag : r.kind.filePage? = some p)
        (identity : p.file = page.file) := identity ▸ region_file_in_use space inTree tag
    have impossible := fresh_file_unused k
    rw [←same] at impossible
    cases tag : r.kind <;> simp [AddressSpace.Region.mapping,tag,AddressSpace.BackingKind.advance,
      AddressSpace.BackingKind.filePage?] at named <;> subst_vars <;>
      exact impossible (used (by assumption : AddressSpace.FilePage) (by simp [tag,AddressSpace.BackingKind.filePage?]) rfl)

/-- An unregistered return from a quiet task preserves the three kernel tables
used by the VM file-writer invariant. -/
theorem quiet_return_vm_tables {s u : KernelState} {p : Machine.Platform} {r : Result} {es value}
    (returned : r.outcome = .returns value)
    (live : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseq = none)
    (step : Engine.completeSyscall p s pid1 r = .next u es) :
    u.external.backing = r.kernel.backing ∧ u.external.fileSystem = r.kernel.fileSystem ∧
      u.external.spaces = r.kernel.spaces := by
  obtain ⟨call,present,refresh⟩ := quiet_user_return returned (fun t found => (live t found).1) step
  let ret := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
  change Rseq.onUserReturn pid1 (.next ret r.events) = .next u es at refresh
  let t := {call.task with phase := Task.Phase.user}
  have current : ret.external.task? pid1 = some t := present
  rcases unregistered_user_return current (live _ (Option.get_mem call.present)).2 refresh with kept | cleared
  · rw [kept]; exact ⟨rfl,rfl,rfl⟩
  · rw [cleared]; exact ⟨rfl,rfl,rfl⟩

-- Preserve the previously published named argument for existing callers.

end ProvableZdr.Gate.Proof.Files
