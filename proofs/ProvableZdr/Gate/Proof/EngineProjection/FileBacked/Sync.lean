import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Bounds
import LinuxUserProofs.Process.SyncFilePair

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A copy-on-write PTE keeps its own physical page when the kernel refreshes
the pages that still show the inode. -/
def CopyBacked (sp : AddressSpace) : Prop :=
  ∀ (v : Nat) p, sp.pages[v]? = some p → p.fileState = .copy → p.backing.isSome = true

private abbrev updated := privconst% LinuxUserProofs.Process.SyncFilePair LinuxUserProofs.EngineProjection.updated

private theorem updatedFile {table : Std.TreeMap Nat BackingStore.PageId} {kind data}
    (dense : ∀ i < BackingStore.pageCount Llama2c.ckptLen, (table.get? i).isSome = true)
    (bounds : ∀ fp, AddressSpace.BackingKind.filePage? kind = some fp →
      fp.file = soloPorts.model ∧ fp.index < BackingStore.pageCount Llama2c.ckptLen)
    (copy : AddressSpace.Page.fileState data = .copy → data.backing.isSome = true) :
    ((updated soloPorts.model Llama2c.ckptLen table (some kind) data).backing.isNone &&
      kind.filePage?.isSome) = false := by
  cases kind <;> try simp only [AddressSpace.BackingKind.filePage?,Option.isSome_none,Bool.and_false]
  case privateFile p =>
    obtain ⟨target,lt⟩ := bounds p rfl
    change ((if p.file != soloPorts.model then data else
      if BackingStore.pageCount Llama2c.ckptLen ≤ p.index then ⟨none,.file⟩ else
      if data.fileState == .copy then data else ⟨table.get? p.index,.file⟩ : AddressSpace.Page).backing.isNone && true) = false
    by_cases privateCopy : data.fileState = .copy
    · simpa [target,Nat.not_le_of_gt lt,privateCopy] using copy privateCopy
    · simpa [target,Nat.not_le_of_gt lt,privateCopy] using dense p.index lt
  case sharedFile p _ =>
    obtain ⟨target,lt⟩ := bounds p rfl
    change ((if p.file != soloPorts.model then data else
      if BackingStore.pageCount Llama2c.ckptLen ≤ p.index then {data with backing := none}
      else {data with backing := table.get? p.index} : AddressSpace.Page).backing.isNone && true) = false
    simpa [target,Nat.not_le_of_gt lt] using dense p.index lt

/-- Synchronizing the dense checkpoint supplies physical pages for all of its
file VMAs, including a newly installed mapping with initially empty PTEs. -/
theorem syncCheckpoint {k : KernelData} {sid sp table}
    (row : k.space? sid = some sp) (extent : RegionBounds sp) (copies : CopyBacked sp)
    (contents : k.fileSystem.contents.get? soloPorts.model = some (.known Llama2c.ckptLen table))
    (dense : ∀ i < BackingStore.pageCount Llama2c.ckptLen, (table.get? i).isSome = true) :
    ∃ out, (k.syncFile soloPorts.model).space? sid = some out ∧ RegionBounds out ∧ Backed out := by
  obtain ⟨out,atOut,regions,_,_,_,pages⟩ := (privconst% LinuxUserProofs.Process.SyncFilePair
    LinuxUserProofs.EngineProjection.sync_image) row contents dense
  refine ⟨out,atOut,fun key r found => extent key r (regions ▸ found),?_⟩
  intro v m found
  unfold AddressSpace.mapping? at found
  simp only [Option.bind_eq_bind,Std.TreeMap.get?_eq_getElem?,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at found
  obtain ⟨outPage,pageOut,⟨start,r⟩,outRegion,rfl⟩ := found
  obtain ⟨data,page,changed⟩ := Option.map_eq_some_iff.mp ((pages v).symm.trans pageOut)
  have preRegion : sp.region? v = some (start,r) := by simpa only [AddressSpace.region?,regions] using outRegion
  let old := r.mapping (v-start) data
  have observed : sp.mapping? v = some old := by
    simp [AddressSpace.mapping?,Std.TreeMap.get?_eq_getElem?,page,preRegion,old]
  rw [observed] at changed
  cases changed
  exact updatedFile dense (fun fp => extent.mapping observed (p := fp)) (copies v data page)

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
