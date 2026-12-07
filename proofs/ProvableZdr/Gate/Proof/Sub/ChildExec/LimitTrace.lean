import ProvableZdr.Gate.Proof.Sub.ChildExec.SetupHistory

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

private theorem born_rows {pre f tid p} (src : SourceFacts pre f.before)
    (birth : Birth pre f tid p) : Rows f.after tid := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have pc := (src.extra.pendingFork _ _ row phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  apply Row.off
  change Off call.entry.returnPoint.rip.toNat
  rw [pc]; exact off_of_check rfl

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
