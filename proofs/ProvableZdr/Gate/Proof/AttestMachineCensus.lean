import ProvableZdr.Gate.Proof.AttestSiteSteps
import ProvableZdr.Gate.Proof.ReceiveRunSilent

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- At ATTEST only the completed-call census is site-specific. PID 1 runs
and switches silently, and the machine excludes both a child notification
and a triggered timerfd. -/
theorem attest_census_of_completions (calls : AttestCompletions MachineInv) : AttestSiteSteps MachineInv := by
  refine @attest_site_steps MachineInv ?_ @calls ?_ ?_ ?_
  · intro h s w i u es _ mi site step
    have selected : s.external.current = some pid1 := by
      cases cur : s.external.current with
      | none => simp [Engine.step,cur] at step
      | some tid => rw [attest_actor site tid (by simp [actor,cur])]
    exact Receive.pid1_run_silent mi selected step
  · intro h s w u es _ mi _ _ step
    exact Receive.pid1_schedule_silent mi step
  · intro h s w a _ mi _ _
    obtain ⟨_,procs⟩ := mi.procs
    exact procs.noNotification
  · exact fun mi => mi.timers

end ProvableZdr.Gate.Proof
