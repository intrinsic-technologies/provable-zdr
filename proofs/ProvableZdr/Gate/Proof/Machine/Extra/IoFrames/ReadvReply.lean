import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadvGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TransferRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames

theorem readvReply : ForNumber 19 RowsSocketsDescriptions := by
  intro h s w tid answers r call inv mi sites pending number ran alive
  let raw := Engine.syscallArguments call.entry.context
  have nr : Engine.syscallNumber call.entry.context = 19 := BitVec.eq_of_toNat_eq number
  rw [nr] at ran
  obtain ⟨child,engine⟩ := engine_of_readv mi call number
  have reads := engine_read_fd mi child engine call (.inr number)
  have which : catalog.lookup 19 = some (fun a => growingStacks (Files.Readv.execute (.decode a))) := rfl
  obtain ⟨last,completed,result⟩ := execute_handler which
    (fun ok => (sn_growing (sn_readv _) ok).2 inv.endpoint.noKvm) ran
  rw [result]
  exact transfer_retries call mi reads (fun t => t.grow)
    (fun own target => readv_growth (Files.Readv.Arguments.decode raw) own target)
    (fun target ok _ => readv_body (Files.Readv.Arguments.decode raw) target ok) completed alive

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
