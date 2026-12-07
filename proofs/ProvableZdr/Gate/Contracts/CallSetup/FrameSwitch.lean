import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import LinuxUserProofs.Process.ScheduleFrame
import LinuxUserProofs.VM.Timer

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86

/-- The actual parked-to-user switch delivers signals after installing the
incoming context and storing the outgoing parent's or child's rseq flag. -/
theorem parked_switch_delivery {s u : KernelState} {fromTid toTid : Tid} {outgoing incoming : Task}
    {saved : Machine.ThreadContext} {es : List Event}
    (different : fromTid ≠ toTid) (current : s.external.current = some fromTid)
    (fromTask : s.external.task? fromTid = some outgoing) (runs : outgoing.phase = .user)
    (toTask : s.external.task? toTid = some incoming) (parked : incoming.phase = .parked saved)
    (groupLives : (s.external.process? incoming.process).bind (·.groupExit) = none)
    (step : Engine.step P s (.schedule toTid) = .next u es) :
    let old := {Rseq.scheduleRefresh outgoing with phase := .parked (Machine.ThreadContext.capture s)}
    let k := {s.external.setTask fromTid old with current := some toTid}
    let after := k.setTask toTid {incoming with phase := .user}
    Engine.deliverSignals P {saved.installUser s with external := after} toTid [] = .next u es := by
  obtain ⟨ref,atTarget,eq⟩ := taskAt?_of_task? toTask
  have noWork : incoming.exitWork = none := by simp [Task.exitWork,parked]
  have scheduled : Engine.schedule P s toTid = .next u es := by
    simpa only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] using step
  unfold Engine.schedule at scheduled
  simp only [Id.run,atTarget,eq,parked,groupLives,current,fromTask,runs] at scheduled
  by_cases debug : Machine.debugPending s = true
  · by_cases shadow : (Machine.ThreadContext.capture s).inShadow = true <;> simp [different,debug,shadow] at scheduled
  by_cases shadow : (Machine.ThreadContext.capture s).inShadow = true
  · simp [different,shadow] at scheduled
  · by_cases ring : s.CPL = 3
    · simp [different,debug,shadow,ring,noWork] at scheduled
      exact scheduled
    · simp [different,debug,shadow,ring] at scheduled

end ProvableZdr.Gate.Proof.CallSetup
