import ProvableZdr.Gate.Proof.EngineProjection.WriterAlloc
import ProvableZdr.Gate.Proof.EngineProjection.ReleasePosition

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Installing a new description leaves every existing offset alone and checks
the initial position of the new description. -/
theorem install {k : KernelData} (old : Bounded k.openFiles) (table fd f flag)
    (bound : ∀ ino, f.target = .file ino → f.offset ≤ Syscalls.Files.maxFileOffset) :
    Bounded (k.installOpenFile table fd f flag).openFiles := by
  intro key g ino row target
  rw [openFiles_installOpenFile] at row
  split at row
  · cases row; exact bound _ target
  · exact old row target

private theorem openEffect {k rs req} (choice : Syscalls.Files.Open.Choice k rs req)
    (old : Bounded k.openFiles) : Bounded (Syscalls.Files.Open.effect k rs req choice).kernel.openFiles := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    intro key f inode row tag
    refine install ?_ _ _ _ _ (fun _ _ => Nat.zero_le _) row tag
    show Bounded (if _ then _ else _ : KernelData).openFiles
    split
    · intro key f ino row kind
      rw [(Sub.HandlerWalks.Live.truncateFile_tables ..).2] at row
      exact old row kind
    · exact fun {_ _ _} row tag => old row tag
  | created reservation _ _ _ _ _ _ _ _ =>
    exact fun {_ _ _} row tag => install old rs.fileTableId reservation.descriptor _
      (req.flags &&& Syscalls.Files.OpenFlags.O_CLOEXEC != 0) (fun _ _ => Nat.zero_le _) row tag
  | failed err why =>
    cases why <;> first | exact fun {_ _ _} row tag => old row tag | skip
    case truncation st =>
      cases st <;> first | exact fun {_ _ _} row tag => old row tag | skip
      change Bounded (k.truncateFileContents _ 0).openFiles
      intro key f ino row kind
      rw [(Sub.HandlerWalks.Live.truncateFileContents_tables ..).2] at row
      exact old row kind

theorem openFile {s : KernelState} {raw answers r} (mi : MachineInv s) (old : Bounded s.external.openFiles)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r) : Bounded r.kernel.openFiles := by
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Syscalls.Files.Open.execute (.decode a))) := rfl
  obtain ⟨_,last,space,post,body,_,sweep,eq⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [eq]
  intro key f ino row tag
  refine Installs.retry_fields (P := fun k => Bounded k.openFiles) (Q := fun k => Bounded k.openFiles) ?_ ?_ old body row tag
  · intro k space addr len perm kind before
    unfold StackGrowth.grow
    split <;> exact fun {_ _ _} row tag => before row tag
  · intro ctx l v before inner
    obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect (request := (Syscalls.Files.Open.Arguments.decode raw).toRequest) inner
    rw [actual]
    exact fun {_ _ _} row tag => openEffect choice before row tag

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
