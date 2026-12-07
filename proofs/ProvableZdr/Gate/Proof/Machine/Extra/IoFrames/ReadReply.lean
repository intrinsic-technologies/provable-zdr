import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarReadGrowth

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames

theorem readReply : ForNumber 0 RowsSocketsDescriptions := by
  intro h s w tid answers r call inv mi sites pending number ran alive
  let raw := Engine.syscallArguments call.entry.context
  have nr : Engine.syscallNumber call.entry.context = 0 := BitVec.eq_of_toNat_eq number
  rw [nr] at ran
  have which : catalog.lookup 0 = some (fun a => growingStacks (Files.Read.execute (.decode a))) := rfl
  obtain ⟨last,completed,result⟩ := execute_handler which
    (fun ok => (sn_growing (sn_read _) ok).2 inv.endpoint.noKvm) ran
  rw [result]
  exact reply_retries call mi (scalarTargets_of_call mi call raw) (fun t => t.grow)
    (fun own target => read_growth_selected (Files.Read.Arguments.decode raw) own target)
    (fun grew host own target ok _ => SelectedFrame.reply call raw mi.sockets grew host
      (read_body_selected (Files.Read.Arguments.decode raw) own.sockets target ok)) completed alive

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
