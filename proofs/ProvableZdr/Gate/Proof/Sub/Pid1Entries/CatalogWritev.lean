import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogIODispatch
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WritevCase

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls
open Extra.KernelStop.IoFrames Quiet.Handlers

theorem writev (q : FsContext → Prop) : RawRows q [20] := by
  intro h s w tid answers r call _ src _ member ran all
  have number := List.mem_singleton.mp member
  obtain ⟨child, engine⟩ := engine_of_writev src.machine call number
  have target := engine_pipe_fd src.machine child engine call (.inr number)
  rw [BitVec.eq_of_toNat_eq (y := 20#64) number] at ran
  apply of_table_eq _ all
  refine ioDispatch (op := fun a => Files.Writev.execute (.decode a)) src.machine rfl target
    (fun _ id start n perm kind held => held.grow id start n perm kind) ?_ ran
  intro c last out pipe prior accepted
  exact writev_pipe_body_with (fun k _ u => RetryIO.StateAt k k → Same k u)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ {_ _ _} run state => (pipeVector _ _ _ _ _ true state run).1)
    _ pipe accepted prior

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
