import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarWriteGrowth

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

theorem write_reply_nonfile {s : KernelState} {tid answers r} (raw : RawArguments)
    (call : KernelData.PendingSyscall s.external tid) (mi : MachineInv s) (free : VM.NoKvm s.external)
    (other : NoFileFd (raw.arg1.setWidth 32).toNat s.external)
    (ran : Syscalls.execute s.external 1 raw answers (Engine.cpuInfo P) = .ok r) :
    RowsSocketsDescriptions r.outcome tid raw s.external r.kernel := by
  intro alive
  let fd := (raw.arg1.setWidth 32).toNat
  have which : catalog.lookup 1 = some (fun a => growingStacks (Files.Write.execute (.decode a))) := rfl
  obtain ⟨last,completed,result⟩ := execute_handler which (fun ok =>
    (sn_growingOf (NoFileFd fd) (fun _ id start count perm kind h => h.grow id start count perm kind)
      (fun nf done_ => sn_writeNoFile (Files.Write.Arguments.decode raw) nf done_) other ok).2 free) ran
  rw [result]
  apply reply_retries (targets := fun k => ScalarTargets fd (selectedSocket raw s.external) k ∧ NoFileFd fd k) call mi
    ⟨scalarTargets_of_call mi call raw,other⟩
    (fun target i st n perms kind => ⟨target.1.grow i st n perms kind,target.2.grow i st n perms kind⟩) _ _ completed alive
  · intro c id start n rem own target failed
    exact write_nonfile_growth (Files.Write.Arguments.decode raw) own target.1 target.2 failed
  · intro c after out grew host own target body ne
    exact SelectedFrame.reply call raw mi.sockets grew host
      (write_nonfile_body (Files.Write.Arguments.decode raw) own.sockets target.1 target.2 body ne)

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
