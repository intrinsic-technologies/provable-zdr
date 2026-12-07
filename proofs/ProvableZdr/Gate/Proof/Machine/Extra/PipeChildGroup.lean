import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteSource
import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A resumed child owns its process. The separate init task prevents a fatal
self-signal from advancing all exit stages in this one handler call. -/
theorem pipe_child_group {s : KernelState} {k tid t entry wait} (mi : MachineInv s) (other : tid ≠ pid1)
    (found : s.external.task? tid = some t) (blocked : t.phase = .blocked entry wait)
    (grown : KernelFrame.Grows s.external k) :
    let active := pipeRetryCaller k tid t entry
    let caller := {t with phase := Task.Phase.syscall entry}
    ∃ p, active.process? t.process = some p ∧ t.process ≠ .namespaceInit ∧
      (active.threadsInOrder t.process).length ≠ active.tasks.size ∧ active.threadsInOrder t.process = [(tid,caller)] := by
  intro active caller
  obtain ⟨_,facts⟩ := mi.procs
  have leaders := facts.leaders.of_tables grown.quiet.tasks
  have parent : t.process ≠ .namespaceInit := fun eq => other (congrArg ProcessId.leaderTid ((facts.leaders tid t found).symm.trans eq))
  have same (id) : k.task? id = s.external.task? id := by simp only [KernelData.task?,grown.quiet.tasks]
  obtain ⟨p,group⟩ := (KernelFrame.task_resources facts.tasks found (by simp [Task.holdsResources,Task.exitWork,blocked])).1
  have existsGroup : active.process? t.process = some p := by change k.process? t.process = _; simpa only [KernelData.process?,grown.quiet.processes] using group
  obtain ⟨pt,pid1Row,init,_⟩ := mi.pid1.pid1Process.task
  have parentLive : active.task? pid1 = some pt := by
    change (KernelData.setTask _ tid caller).task? pid1 = _
    rw [task?_setTask,ite_eq_right other]; exact (same _).trans pid1Row
  have hit : active.task? tid = some caller := by change (KernelData.setTask _ tid caller).task? tid = _; simp [task?_setTask]
  have liveLeaders : Procs.TaskLeaders active := by
    intro id task atId
    change (KernelData.setTask _ tid caller).task? id = _ at atId
    rw [task?_setTask] at atId
    split at atId
    · rename_i eq; subst id; cases atId; exact facts.leaders tid t found
    · exact leaders id task atId
  exact ⟨p,existsGroup,parent,Procs.fatal_has_peer parentLive init parent,Procs.ExitGroupCall.members liveLeaders hit⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
