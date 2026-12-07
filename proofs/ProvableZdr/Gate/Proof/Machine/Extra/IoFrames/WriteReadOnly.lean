import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.RegularWrite
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.WriteSN

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem refused {f : OpenFile} {c last : Context} {out} (args : Files.Write.Arguments)
    (ro : ¬ f.Writable) (bound : Files.WriteDescription c.kernel args.descriptor.toNat f)
    (run : (Files.Write.execute args).run c = .ok (out,last)) :
    ∃ v, out = .returns v ∧ last.kernel = c.kernel := by
  unfold Files.Write.execute at run
  have trail := Transfers.run_get_bind run
  dsimp only at trail
  obtain ⟨table,c1,tableRun,trail⟩ := run_bind_ok trail
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨sp,c2,spaceRun,trail⟩ := run_bind_ok trail
  obtain ⟨d,c3,fdRun,trail⟩ := run_bind_ok trail
  have mid := (Walk.Reads.descriptor _ _ _ fdRun).trans (Walk.Reads.space spaceRun)
  cases d with
  | none => cases trail; exact ⟨_,rfl,mid⟩
  | some d =>
    dsimp only at trail
    have actual := bound table found d (Transfers.run_descriptorContext fdRun)
    obtain ⟨ck,c4,checked,trail⟩ := run_bind_ok trail
    have kernel := (Transfers.checkedWrite _ _ _ _ checked).trans mid
    cases ck with
    | error err => cases trail; exact ⟨_,rfl,kernel⟩
    | ok access => exact (ro (actual ▸ access.writable)).elim

/-- A read-only description makes the write fail before its file operation runs. -/
theorem readonly_write_dispatch {k raw answers cpu r} {f : OpenFile} (ro : ¬ f.Writable)
    (bound : Files.WriteDescription k (raw.arg1.setWidth 32).toNat f)
    (run : Syscalls.execute k 1 raw answers cpu = .ok r) : r.kernel.fileSystem = k.fileSystem := by
  obtain ⟨_,_,_,_,_,frame,_,sweep,result⟩ := Files.write_dispatch_return
    (property := fun _ u => u.fileSystem = k.fileSystem) run (fun {out last} ok => by
      apply KernelFrame.stack_retries_with
        (S := fun u => Files.WriteDescription u (raw.arg1.setWidth 32).toNat f ∧ u.fileSystem = k.fileSystem)
        (Q := fun out u => ∃ v, out = .returns v ∧ u.fileSystem = k.fileSystem) ⟨bound,rfl⟩ _ _ ok
      · intro c id start count rest stack prior failed boundary
        refine ⟨prior.1.grow _ _ _ _ _,?_⟩
        unfold StackGrowth.grow
        split <;> exact prior.2
      · intro c last out prior completed
        obtain ⟨v,r,eq⟩ := refused (.decode raw) ro prior.1 completed
        exact ⟨v,r,(congrArg KernelData.fileSystem eq).trans prior.2⟩)
  rw [result,(Files.driver_frame sweep).2.1]
  exact frame

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
