import ProvableZdr.Gate.Proof.Machine.ResumeTrace
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryWait

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

private theorem stale_return_phase {g mid committed u : KernelData} {task entry addr usage v es}
    (same : mid = Resume.started g pid1 task entry)
    (rec : Resume.Recorded (.child .stalePid addr usage) entry mid (.returns v) committed)
    (released : (let final := {committed with current := Resume.restoredSelection g committed (.returns v)}
      final.releaseOpenFilesChecked ((Wait.child .stalePid addr usage).releaseOrder final.openFileHeld)) = .ok (u,es)) :
    ∃ t, u.task? pid1 = some t ∧ t.phase = (Resume.returnedTask task entry (.child .stalePid addr usage) v).phase := by
  cases rec with
  | returns id previous _ cur found =>
    have idEq : id = pid1 := Option.some.inj (cur.symm.trans (same ▸ rfl))
    subst id
    have old : previous = {task with phase := .syscall entry} := by
      rw [same] at found
      simpa [Resume.started,task?_setTask] using found.symm
    subst previous
    cases released
    exact ⟨_,by simp [KernelData.task?,KernelData.setTask,Resume.returnedTask],rfl⟩

/-- The raw stale-PID retry parks ECHILD, or saves an interrupted syscall if
the engine selected the interrupt operation. Neither records a positive PID. -/
private theorem stale_trace {g u task entry addr usage}
    (trace : Resume.RetryTrace g u pid1 task entry (.child .stalePid addr usage)) :
    ∃ t, u.task? pid1 = some t ∧
      (t.phase = .interrupted entry Errno.ERESTARTSYS ∨ t.phase = .parked (entry.complete Errno.ECHILD.result)) := by
  cases trace with
  | intro chosen start acted rec released =>
    cases chosen with
    | signal op => cases op
    | interrupt op =>
      cases op
      cases acted
      obtain ⟨t,found,phase⟩ := stale_return_phase start rec released
      exact ⟨t,found,.inl phase⟩
    | retry op =>
      cases op
      obtain ⟨rfl,kernel⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryWait
        ProvableZdr.Gate.Proof.Procs.Retry.stale_run) acted
      obtain ⟨t,found,phase⟩ := stale_return_phase (kernel.trans start) rec released
      exact ⟨t,found,.inr phase⟩

/-- A resumed stale wait cannot be the collecting edge used by childAfter.
The actual retry trace includes stack growth and the final driver sweep. -/
theorem stale_wait_not_collected {s u : KernelState} {task entry addr usage answers es c n}
    (mi : MachineInv s) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child .stalePid addr usage))
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some c)
    (value : c.result = some n) : n < 0 := by
  obtain ⟨r,ran,final⟩ := Resume.resume_cases step
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨_,_,_,_,_,_,after,row,phase,_,trace,_⟩ := Resume.resume_trace_full
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets (facts.waits pid1) ran
  cases Option.some.inj (row.symm.trans found)
  cases phase.symm.trans blocked
  obtain ⟨t,got,interrupt | parked⟩ := stale_trace trace
  all_goals
    have last : u.external.task? pid1 = some t := by simpa only [final,KernelData.task?,after.tasks] using got
    obtain ⟨_,_,_,_,_,_,_,_,res⟩ := Contracts.Attempt.call_resume (e := ⟨s,.resume pid1 answers,u,es⟩) rfl seen
    have ret := res.symm.trans value
  · simp [Contracts.Attempt.callValue,last,interrupt] at ret
  · have signed : Errno.ECHILD.result.toInt = n := by
      simpa [Contracts.Attempt.callValue,last,parked,Contracts.Attempt.complete_rax] using ret
    rw [← signed]; decide

end ProvableZdr.Gate.Proof.Extra.ChildTrack
