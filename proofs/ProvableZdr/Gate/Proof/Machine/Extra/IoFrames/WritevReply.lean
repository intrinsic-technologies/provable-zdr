import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WritevCase
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeFrame
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TransferRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.IoRetry Sub.IoRetry.GrewWalk

theorem writevReply : ForNumber 20 RowsSocketsDescriptions := by
  intro h s w tid answers r call inv mi sites pending number ran alive
  let raw := Engine.syscallArguments call.entry.context
  let fd := (raw.arg1.setWidth 32).toNat
  have nr : Engine.syscallNumber call.entry.context = 20 := BitVec.eq_of_toNat_eq number
  rw [nr] at ran
  obtain ⟨child,engine⟩ := engine_of_writev mi call number
  have pipes : PipeFd fd s.external := engine_pipe_fd mi child engine call (.inr number)
  have which : catalog.lookup 20 = some (fun a => growingStacks (Files.Writev.execute (.decode a))) := rfl
  obtain ⟨last,completed,result⟩ := execute_handler which (fun run =>
    (sn_growingOf (NoFileFd fd) (fun _ id start count perm kind prop => prop.grow id start count perm kind)
      (fun noFile done_ => sn_writevNoFile (Files.Writev.Arguments.decode raw) noFile done_) pipes.noFile run).2 inv.endpoint.noKvm) ran
  rw [result]
  apply transfer_retries call mi pipes (fun t => t.grow)
    (fun own target => writev_pipe_growth (Files.Writev.Arguments.decode raw) own target) _ completed alive
  intro c end_ out pipe body ne
  have edits := writev_pipe_body_with (fun k o u => o ≠ .exits → PipeEdit k u)
      (fun _ _ _ => .refl _) (fun f obj i addr n => PipeEdit.vector f obj i addr n)
      (Files.Writev.Arguments.decode raw) pipe body ne
  exact edits.transferFrame

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
