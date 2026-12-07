import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterWriteSource

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs ChildTrack Sub.ChildExecPath CallSetup Sub.ChildSetup

/-- Recover the actual pipe and its descriptor from the reporter's saved entry. -/
theorem childWriteSlot {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (number : Engine.syscallNumber call.entry.context = 1) :
    ∃ pipe, descriptorFile? s tid ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat =
      some (Llama2c.pipeFile pipe 1) := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  cases ph with
  | setup j =>
    have nums := setup_call_numbers src.machine other walk.last gate call
    rw [number] at nums
    exact (by decide : (1#64).toNat ∉ ([33,117,119,302,59] : List Nat)) nums |>.elim
  | engine => exact (gate walk.last.2).elim
  | engineExit | killed | loaderDeath | reporterExit => exact (nomatch walk.last.2.symm.trans saved)
  | retired => exact (nomatch walk.last.2.symm.trans found)
  | reporter j =>
    obtain ⟨⟨_,before⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
    have small := (birth.statusFd_bounds before origin.machine (last_segment (cut ▸ inv.reached)).1).2
    rcases reporterState_of_walk inv src other cut birth live walk with outside | state
    · rcases outside _ found with image | ⟨_,exits⟩
      · exact (gate image).elim
      · cases phase.symm.trans exits
    · have write := markerWriteEntry walk.last state.2.1.2 saved number
      obtain ⟨id,named,opened⟩ := write.file
      have fd : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = p.statusFd := by
        rw [BitVec.toNat_setWidth,write.fd,Nat.mod_eq_of_lt (by omega)]
      have exactFile : (descriptorId s tid p.statusFd).bind s.external.openFiles.openFiles.get? =
          some (Llama2c.pipeFile p.status 1) := by rw [named]; exact opened
      exact ⟨p.status, by simpa [fd,descriptorFile?,descriptorId,Option.bind_assoc] using exactFile⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
