import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.SocketWrite
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeBodies
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Sub.CatalogFrames

private theorem driver {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) :
    Quiet.Handlers.Walk.Act ReadTree.Same (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  rintro c last out ⟨⟩
  rfl

private theorem ops {k : KernelData} {table : FileTable} (d : Files.DescriptorContext k table)
    (sp b n access) (other : NoFileTarget d.openFile.target) (plain : Transfers.TransferTarget d.openFile.target)
    {c last : Context} {out} (vs : OnlyVsockSockets c.kernel)
    (run : (Files.FileOperations.write d sp b n access).run c = .ok (out,last)) : ReadTree.Same c.kernel last.kernel := by
  unfold Files.FileOperations.write at run
  split at run <;> first
    | exact (other.1 _ (by assumption)).elim
    | exact (other.2 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact pipeWrite_tree _ _ _ _ _ run
    | exact socket_write_tree _ _ vs run
    | (cases run; done)
    | skip
  split at run
  · obtain ⟨v,m,called,rest⟩ := run_bind_ok run
    cases rest
    exact driver (by assumption) _ called
  · contradiction

private theorem body {c last : Context} {out} (a : Files.Write.Arguments)
    (vs : OnlyVsockSockets c.kernel) (targets : Transfers.CallerTargets c.kernel)
    (other : NoFileFd a.descriptor.toNat c.kernel)
    (run : (Files.Write.execute a).run c = .ok (out,last)) : ReadTree.Same c.kernel last.kernel := by
  unfold Files.Write.execute at run
  have trail := Transfers.run_get_bind run
  dsimp only at trail
  obtain ⟨table,c1,tableRun,trail⟩ := run_bind_ok trail
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨sp,c2,spaceRun,trail⟩ := run_bind_ok trail
  obtain ⟨d,c3,fdRun,trail⟩ := run_bind_ok trail
  have mid := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun)
  cases d with
  | none => cases trail; rw [mid]; rfl
  | some d =>
    dsimp only at trail
    have fd := Transfers.run_descriptorContext fdRun
    have actual := other _ _ _ found (fd ▸ d.descriptorPresent) d.openFilePresent
    have plain := targets _ _ _ _ found d.descriptorPresent d.openFilePresent
    obtain ⟨ck,c4,checked,trail⟩ := run_bind_ok trail
    have kernel := (Transfers.checkedWrite _ _ _ _ checked).trans mid
    cases ck with
    | error err => cases trail; rw [kernel]; rfl
    | ok allow =>
      exact Eq.trans (ops d _ _ _ allow actual plain (kernel ▸ vs) trail) (congrArg KernelData.fileSystem kernel)

/-- An absent descriptor or a non-file gate descriptor preserves the entire tree. -/
theorem other_write_dispatch {k raw answers cpu r} (vs : OnlyVsockSockets k) (targets : Transfers.CallerTargets k)
    (other : NoFileFd (raw.arg1.setWidth 32).toNat k) (free : VM.NoKvm k)
    (run : Syscalls.execute k 1 raw answers cpu = .ok r) : r.kernel.fileSystem = k.fileSystem := by
  let fd := (raw.arg1.setWidth 32).toNat
  obtain ⟨last, completed, result⟩ := execute_handler (handler := fun raw => growingStacks (Files.Write.execute (.decode raw))) rfl
    (fun ok => (sn_growingOf (NoFileFd fd) (fun _ id start count perm kind h => h.grow id start count perm kind)
      (fun nofile ran => sn_writeNoFile (.decode raw) nofile ran) other ok).2 free) run
  rw [result]
  apply KernelFrame.stack_retries_with (S := fun u => OnlyVsockSockets u ∧ Transfers.CallerTargets u ∧
    NoFileFd fd u ∧ u.fileSystem = k.fileSystem) (Q := fun _ u => u.fileSystem = k.fileSystem) ⟨vs,targets,other,rfl⟩ _ _ completed
  · intro c id start count rest stack prior failed boundary
    refine ⟨?_,prior.2.1.grow _ _ _ _ _,prior.2.2.1.grow _ _ _ _ _,?_⟩ <;> unfold StackGrowth.grow <;> split
    all_goals first | exact prior.1 | exact prior.2.2.2
  · intro c last out prior ok
    exact Eq.trans (body _ prior.1 prior.2.1 prior.2.2.1 ok) prior.2.2.2

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
