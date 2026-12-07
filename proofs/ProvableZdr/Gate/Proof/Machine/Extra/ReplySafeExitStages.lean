import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitGroup

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs Procs.ExitGroupCall

/-- The last child leader can finish notification during an uninterrupted group exit. -/
theorem notifyStage {ctx : Context} {tid task work child clear}
    (a : Active child ctx.kernel) (otherTid : tid ≠ pid1)
    (selected : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (stage : work.stage = .notify) :
    ∃ last, (Exit.advance work clear).run ctx = .ok (.exits,last) ∧ last.kernel.task? tid = none := by
  have facts := a.handler.facts
  have leader := facts.leaders tid task found
  obtain ⟨g,group⟩ := row_process facts.tasks found
  rw [leader] at group
  let k := VM.retireExitTask ctx.kernel tid tid.toProcessId
  have ret : Retirement ctx.kernel k tid := Retirement.retire _ _ _ _ found group
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => otherTid (congrArg ProcessId.leaderTid eq)
  have atGroup := ret.other .namespaceInit other
  have atInit : k.task? pid1 = ctx.kernel.task? pid1 := by rw [ret.task,ite_eq_right otherTid]
  have tables := ret.rest
  simp only [restView,Prod.mk.injEq] at tables
  have init : Pid1ProcessFacts k := by
    refine ⟨ret.root.trans a.init.rootNamespace,tables.2.2.2.2.2.2.1.trans a.init.reaper,?_,?_⟩
    · rw [atInit]; exact a.init.task
    · rw [atGroup]; exact a.init.group
  have quiet : Cleanup.Pid1SignalsQuiet k :=
    ⟨fun t hit => a.quiet.task t (atInit.symm.trans hit),fun p hit => a.quiet.group p (atGroup.symm.trans hit)⟩
  obtain ⟨_,proc,_,present,_⟩ := ret.group
  obtain ⟨next,finish,shape⟩ := finish_child_cases
    ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitNotify ProvableZdr.Gate.Proof.Procs.Retirement.parents) ret facts.parents)
    init quiet (fun p hit => a.handler.ready.actions .namespaceInit p (atGroup.symm.trans hit) _)
    other present (proc.groupExit.getD work.status) work.status
  have same : k = (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.removedLeader) ctx.kernel tid task.process := by
    simp only [leader,k,VM.retireExitTask,show tid.toProcessId.leaderTid = tid from rfl,beq_self_eq_true,ite_true]
    rfl
  have noChildren := ret.noChildren facts otherTid
  have noMembers := ret.noMembers facts.leaders
  rw [← leader,same] at present finish noMembers
  rw [same] at noChildren
  have body := notify_stage_of_last_leader (ctx := ctx) selected
    (by simpa only [KernelData.currentTask?,selected,Option.bind_some] using found)
    stage (by rw [leader]; rfl) (leader ▸ other) noChildren noMembers present finish
  have clearEq : Exit.advance work clear = Exit.advance work := by simp only [Exit.advance,stage]
  rw [← clearEq] at body
  exact ⟨_,body,(exit_notify_body facts a.init a.quiet a.handler.ready.actions a.handler.empty
    otherTid selected found stage body).2.2⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
