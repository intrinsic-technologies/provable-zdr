import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Cases
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Inode
import ProvableZdr.Gate.Proof.Machine.ChildOpen

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

/-- Which mutating lookup paths are possible for this request at the captured filesystem. -/
structure OpenSites (tid : Tid) (k : KernelData) (rs : Open.Resources) (req : Open.Request) : Prop where
  create : ∀ path, Open.prepare k rs req = .ready path → ∀ parent name md,
    Open.lookup k rs req path = .creatable parent name md → tid = pid1 ∧ k.freshFile = 7
  truncate : ∀ path, Open.prepare k rs req = .ready path → ∀ file md,
    Open.lookup k rs req path = .existing file md → req.truncates (k.fileSystem.isDeviceNode file) = true →
    tid = pid1 ∧ file = 7

private theorem apart {tid : Tid} {i file : FileId} (allowed : tid = pid1 ∧ file = 7)
    (safe : tid ≠ pid1 ∨ i ≠ 7) : i ≠ file := by
  rcases allowed with ⟨rfl, rfl⟩
  exact safe.resolve_left (fun ne => ne rfl)

theorem openChoice_fileSystem {tid : Tid} {k rs req} (sites : OpenSites tid k rs req)
    (choice : Open.Choice k rs req) {i} (safe : tid ≠ pid1 ∨ i ≠ 7) :
    let fs := (Open.effect k rs req choice).kernel.fileSystem
    fs.metadata.get? i = k.fileSystem.metadata.get? i ∧ fs.contents.get? i = k.fileSystem.contents.get? i := by
  cases choice with
  | openedExisting _ path copied file md lookup _ target next opened =>
    obtain ⟨rfl, _⟩ := Opens.opened_source opened
    simp only [Open.effect, Files.truncate_on_open_eq]
    split
    · rename_i trunc
      simp only [Bool.and_eq_true] at trunc
      exact Inode.truncate next file 0 rs.credentials i
        (apart (sites.truncate path copied file md lookup trunc.1) safe)
    · exact ⟨rfl,rfl⟩
  | created _ path copied parent name md lookup _ _ =>
    exact Inode.create _ parent name _ _ i (apart (sites.create path copied parent name md lookup) safe)
  | failed err why =>
    cases why <;> try exact ⟨rfl, rfl⟩
    case createdAfterLookup =>
      exact Inode.create _ _ _ _ _ i (apart (sites.create _ (by assumption) _ _ _ (by assumption)) safe)
    case truncation _ path copied file md lookup trunc _ _ state =>
      cases state
      · exact ⟨rfl,rfl⟩
      · exact Inode.truncateContents k file 0 i (apart (sites.truncate path copied file md lookup trunc) safe)

/-- The regular-file lookup is the only source-specific premise. Stack retries and the
return-path driver sweep preserve both inode tables. -/
theorem openFileSystem_of_sites {k : KernelData} {raw answers cpu r} {tid : Tid}
    (sites : ∀ {grown}, Files.ModelWrite.Grown (Open.Arguments.decode raw).toRequest.execute k grown →
      ∀ rs, OpenSites tid grown rs (Open.Arguments.decode raw).toRequest)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : FileSystemAway r.outcome tid raw k r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨_, _, _, _, body, _, sweep, result⟩ := Files.dispatch_return which ran
  obtain ⟨grown, rs, choice, growth, actual, _⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Files.ModelOpenKernel ProvableZdr.Gate.Proof.Files.ModelOpen.retry)
      (Open.Arguments.decode raw).toRequest .same body
  intro i safe
  rw [result, (Files.driver_frame sweep).2.1, actual, ← growth.frame.1]
  exact openChoice_fileSystem (sites growth rs) choice safe

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
