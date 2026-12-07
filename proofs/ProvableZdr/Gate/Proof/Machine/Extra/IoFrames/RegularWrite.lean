import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Inode
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

private theorem effect_away {k : KernelData} {table : FileTable} (ctx : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k ctx) :
    Inode.Away ctx.file k.fileSystem (Write.effect k (.file ctx) choice).kernel.fileSystem := by
  have transferred (pos : Nat) (bytes : List UInt8) (cred : Credentials) (id : OpenFileId)
      (opened : OpenFile) (n : Nat) :
      Inode.Away ctx.file k.fileSystem
        ((((k.writeFile ctx.file pos bytes).removeFilePrivileges ctx.file cred).setOpenFileOffset id opened n).fileSystem) :=
    (Inode.write _ _ _ _).trans (Inode.removePrivileges _ _ _)
  cases choice with
  | failedBeforeTransfer failure =>
    simp only [Write.effect,Files.file_write_eq]
    split <;> first | exact .refl _ _ | exact Inode.removePrivileges _ _ _
  | transferred success =>
    simp only [Write.effect,Files.file_write_eq]
    split <;> first | exact .refl _ _ | exact transferred _ _ _ _ _ _
  | stoppedDuringTransfer stopped =>
    simp only [Write.effect,Files.file_write_eq]
    split
    · rename_i empty
      rw [empty]
      exact (Inode.write _ _ _ _).trans (Inode.removePrivileges _ _ _)
    · exact transferred _ _ _ _ _ _

private theorem file_body {file : FileId} {f : OpenFile} {c last : Context} {out}
    (a : Write.Arguments) (target : f.target = .file file)
    (desc : Files.WriteDescription c.kernel a.descriptor.toNat f)
    (ran : (Write.execute a).run c = .ok (out,last)) :
    ∃ value, out = .returns value ∧ Inode.Away file c.kernel.fileSystem last.kernel.fileSystem := by
  let P := fun u : KernelData => Inode.Away file c.kernel.fileSystem u.fileSystem
  apply Files.WriteActions.descriptor_kernel_result (pre := P) (post := fun _ => P)
    a (fun _ _ h => h) _ (Inode.Away.refl file c.kernel.fileSystem) ran
  intro table tabled d fd
  have actual : d.openFile = f := desc table tabled d fd
  have named : d.openFile.target = .file file := actual ▸ target
  refine ⟨⟨file,named⟩, fun space => ?_⟩
  apply Files.WriteActions.file_kernel_result d space a.buffer a.count
    (Files.WriteActions.KernelKeeps.file_size_signal (fileProperty := fun fs _ => Inode.Away file c.kernel.fileSystem fs))
    (fun _ _ h => h)
  · intro fc present cred
    have description := Files.context_description present
    have fid : fc.file = file := OpenTarget.file.inj (fc.targetIsFile.symm.trans (description ▸ named))
    rw [fid]
    exact Inode.removePrivileges _ _ _
  · intro ctx present count choice
    have description := Files.context_description present
    have fid : ctx.file = file := OpenTarget.file.inj (ctx.targetIsFile.symm.trans ((congrArg DescriptorContext.openFile description) ▸ named))
    have away := effect_away ctx choice
    rwa [fid] at away

/-- Scalar writes to a regular description preserve both rows at every other inode,
including seal refusals, partial writes, stack retries and driver release. -/
theorem regular_write_dispatch {file : FileId} {k raw answers cpu r} {f : OpenFile}
    (target : f.target = .file file) (desc : Files.WriteDescription k (raw.arg1.setWidth 32).toNat f)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) :
    Inode.Away file k.fileSystem r.kernel.fileSystem := by
  obtain ⟨_,_,_,_,_,frame,_,sweep,result⟩ := Files.write_dispatch_return
    (property := fun _ u => Inode.Away file k.fileSystem u.fileSystem) ran (fun {out last} run => by
      apply KernelFrame.stack_retries_with
        (S := fun u => Files.WriteDescription u (raw.arg1.setWidth 32).toNat f ∧ u.fileSystem = k.fileSystem)
        (Q := fun out u => ∃ value, out = .returns value ∧ Inode.Away file k.fileSystem u.fileSystem)
        ⟨desc,rfl⟩ _ _ run
      · intro c id start count rest stack prior failed boundary
        refine ⟨prior.1.grow _ start count stack.permissions stack.kind,?_⟩
        unfold StackGrowth.grow
        split <;> exact prior.2
      · intro c last out prior ok
        obtain ⟨v,e,away⟩ := file_body _ target prior.1 ok
        exact ⟨v,e,prior.2 ▸ away⟩)
  rw [result,(Files.driver_frame sweep).2.1]
  exact frame

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
