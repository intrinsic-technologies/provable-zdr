import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveWriteFile
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoOpen

/-! # `open` keeps `PipeFrame`

The walk of `IoOpen` for `PipeFrame`. `open` installs one description, whose
target is a file or a driver (`Files.Open.openTarget`), never a pipe; it may create or truncate a
file, which keeps the pipes and the descriptions. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

theorem truncateFileContents_tables (k : KernelData) (file size : Nat) :
    (k.truncateFileContents file size).pipes = k.pipes ∧
      (k.truncateFileContents file size).openFiles.openFiles = k.openFiles.openFiles := by
  unfold KernelData.truncateFileContents
  split
  · exact ⟨rfl, rfl⟩
  · exact PipeFrame.syncFile_tables _ _

theorem truncateFile_tables (k : KernelData) (file size : Nat) (creds : Credentials) :
    (k.truncateFile file size creds).pipes = k.pipes ∧
      (k.truncateFile file size creds).openFiles.openFiles = k.openFiles.openFiles := by
  unfold KernelData.truncateFile
  split
  · exact ⟨rfl, rfl⟩
  · exact truncateFileContents_tables k file size

/-- `open` names a file or a driver. -/
theorem openTarget_plain {k : KernelData} {r : Files.Open.Request} {f : FileId} {m : FileMetadata}
    {o : OpenTarget} {k' : KernelData} (h : Files.Open.openTarget k r f m = .ok (o, k')) :
    ∀ p, o ≠ .pipe p := by
  rintro p rfl
  unfold Files.Open.openTarget at h
  split at h
  · cases h
  · split at h
    all_goals first
      | (cases h; done)
      | (obtain ⟨⟨df, k''⟩, e, hk⟩ := except_map_ok h
         cases hk)

set_option maxHeartbeats 4000000 in
theorem pf_openEffect (k res r c) : PipeFrame k (Files.Open.effect k res r c).kernel := by
  cases c with
  | failed e f =>
    cases f
    all_goals first
      | exact PipeFrame.refl _
      | exact PipeFrame.same
      | (rename_i st
         cases st
         · exact PipeFrame.refl _
         · exact PipeFrame.same (truncateFileContents_tables _ _ _).1
            (truncateFileContents_tables _ _ _).2)
  | openedExisting _ _ _ file metadata _ _ target _ opening =>
    obtain rfl := openTarget_kernel opening
    have plain := openTarget_plain opening
    refine PipeFrame.trans ?_ (PipeFrame.installPlain _ _ _ _ _ (fun p h => plain p h))
    show PipeFrame _ (if _ then _ else _ : KernelData)
    split
    · exact PipeFrame.same (truncateFile_tables _ _ _ _).1 (truncateFile_tables _ _ _ _).2
    · exact PipeFrame.refl _
  | created =>
    refine PipeFrame.trans ?_ (PipeFrame.installPlain _ _ _ _ _ (by intro _ h; cases h))
    exact PipeFrame.same

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeFrame _ _); exact pf_openEffect _ _ _ _))

set_option maxHeartbeats 4000000 in
theorem pf_openResources : Walk.Act PipeFrame Files.Open.Resources.read :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_openResources)

set_option maxHeartbeats 8000000 in
theorem pf_openChoice (k res r) : Walk.Act PipeFrame (Files.Open.Choice.read k res r) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_openChoice)

set_option maxHeartbeats 4000000 in
theorem pf_openRequest (r) : Walk.Act PipeFrame (Files.Open.Request.execute r) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

theorem pf_open (a) : Walk.Act PipeFrame (Files.Open.execute a) := pf_openRequest _

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
