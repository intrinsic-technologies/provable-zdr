import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterFd
import ProvableZdr.Gate.Proof.Machine.Extra.ChildWriteDescriptor

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath CallSetup

/-- A pending pre-exec write names the status writer of the recorded fork. -/
theorem childWriteFd : ChildWriteFd := by
  intro h s w tid inv src other gate pre f tail p ph cut birth walk call number
  obtain ⟨_,found,_⟩ := pendingSyscall_lookup call
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  cases ph with
  | setup j =>
    have nums := setup_call_numbers src.machine other walk.last gate call
    rw [number] at nums
    exact (by decide : (1#64).toNat ∉ ([33,117,119,302,59] : List Nat)) nums |>.elim
  | engine => exact (gate walk.last.2).elim
  | retired => exact (nomatch walk.last.2.symm.trans found)
  | killed | engineExit | loaderDeath | reporterExit => exact (nomatch walk.last.2.symm.trans saved)
  | reporter j =>
    have pc := reporter_entry .write rfl walk.last saved rfl
      (by change (Engine.syscallNumber call.entry.context).toNat = 1; rw [number]; rfl)
    have reg := reporterFd_of_walk inv src other cut birth walk _ saved
      (pc ▸ (by decide : 0x400170 ∈ reporterFdPcs))
    obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
    have small := (birth.statusFd_bounds before facts.machine (last_segment (cut ▸ inv.reached)).1).2
    change ((call.entry.context.get .rdi).toNat % 2^32) = p.statusFd
    rw [show (call.entry.context.get .rdi).toNat = p.statusFd from reg]
    exact Nat.mod_eq_of_lt (by omega)

end ProvableZdr.Gate.Proof.KfSigkill
