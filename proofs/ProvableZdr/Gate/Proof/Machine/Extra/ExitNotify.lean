import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify
import ProvableZdr.Gate.Contracts.Boot.Replies

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs

/-- Notification of the sole child publishes its status and either leaves the
zombie or reaps it. It takes no inputs and never retries a memory access. -/
theorem notify_outcome {s : KernelState} {tid task work answers} (mi : MachineInv s) (child : tid ≠ pid1)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (stage : work.stage = .notify) :
    ∃ next status events,
      let retired := VM.retireExitTask s.external tid tid.toProcessId
      let marked := retired.modifyProcess tid.toProcessId fun p =>
        {p with groupExit := some status, leaderExitStatus := some work.status}
      (next = marked ∨ next = marked.reapProcess tid.toProcessId) ∧
      (advanceExit work).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ =
        .ok (.exits,⟨next,answers,events,none,Engine.cpuInfo P⟩) := by
  obtain ⟨_,facts⟩ := mi.procs
  have leader := facts.leaders tid task found
  obtain ⟨g,group⟩ := row_process facts.tasks found
  rw [leader] at group
  let k := VM.retireExitTask s.external tid tid.toProcessId
  have ret : Retirement s.external k tid := Retirement.retire _ _ _ _ found group
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => child (congrArg ProcessId.leaderTid eq)
  have atGroup := ret.other .namespaceInit other
  have atInit : k.task? pid1 = s.external.task? pid1 := by rw [ret.task,ite_eq_right child]
  have tables := ret.rest
  simp only [restView,Prod.mk.injEq] at tables
  have init : Pid1ProcessFacts k := by
    refine ⟨ret.root.trans mi.pid1.pid1Process.rootNamespace,tables.2.2.2.2.2.2.1.trans mi.pid1.pid1Process.reaper,?_,?_⟩
    · rw [atInit]; exact mi.pid1.pid1Process.task
    · rw [atGroup]; exact mi.pid1.pid1Process.group
  have quiet : Cleanup.Pid1SignalsQuiet k :=
    ⟨fun t hit => mi.pid1.pid1Quiet.task t (atInit.symm.trans hit),fun p hit => mi.pid1.pid1Quiet.group p (atGroup.symm.trans hit)⟩
  obtain ⟨_,proc,_,present,_⟩ := ret.group
  obtain ⟨next,finish,shape⟩ := finish_child_cases
    ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitNotify ProvableZdr.Gate.Proof.Procs.Retirement.parents) ret facts.parents)
    init quiet (fun p hit => mi.defaultActions .namespaceInit p (atGroup.symm.trans hit) _)
    other present (proc.groupExit.getD work.status) work.status
  refine ⟨next,proc.groupExit.getD work.status,[.exit tid.toProcessId (proc.groupExit.getD work.status)],shape,?_⟩
  have same : k = (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.removedLeader) s.external tid task.process := by
    simp only [leader,k,VM.retireExitTask,show tid.toProcessId.leaderTid = tid from rfl,beq_self_eq_true,ite_true]
    rfl
  have noChildren := ret.noChildren facts child
  have noMembers := ret.noMembers facts.leaders
  rw [← leader,same] at present finish noMembers
  rw [same] at noChildren
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  have body := notify_stage_of_last_leader (ctx := {c with failedGrowths := some []}) selected
    (by simpa only [c,KernelData.currentTask?,selected,Option.bind_some] using found)
    stage (by rw [leader]; rfl) (leader ▸ other) noChildren noMembers present finish
  rw [← leader]
  exact VM.growingStacks_run_ok (Exit.advance work) c _ .exits body

theorem exit_notify_stop {s tid task work answers why} (mi : MachineInv s) (child : tid ≠ pid1)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (stage : work.stage = .notify)
    (failed : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  obtain ⟨next,status,events,_,ran⟩ := notify_outcome (answers := answers) mi child selected found stage
  simp only [runOutcome,ran] at failed
  cases answers <;> cases failed
  exact .input _

end ProvableZdr.Gate.Proof.Extra.KernelStop
