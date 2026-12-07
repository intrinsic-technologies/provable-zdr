import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitSource
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs KfSigkill

/-- The notify case of Extra.KernelStop.notify_outcome, retaining the source
group and the event status chosen by finishProcess. -/
theorem notifyStatus {s : KernelState} {tid task work answers} (mi : MachineInv s) (child : tid ≠ pid1)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (stage : work.stage = .notify) :
    ∃ next g, s.external.process? tid.toProcessId = some g ∧
      (advanceExit work).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ =
        .ok (.exits,⟨next,answers,[.exit tid.toProcessId (g.groupExit.getD work.status)],none,Engine.cpuInfo P⟩) := by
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
  obtain ⟨old,was,groups,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
    ProvableZdr.Gate.Proof.KfSigkill.ExitPub.retire_groups) s.external tid tid.toProcessId _ _ present
  cases Option.some.inj (group.symm.trans was)
  refine ⟨next,g,group,?_⟩
  rw [groups]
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


private theorem noNotify {k : KernelData} {answers cpu r tid task work}
    (selected : k.current = some tid) (found : k.task? tid = some task)
    (stage : work.stage ≠ .notify) (raw : runOutcome k answers (advanceExit work) cpu = .ok r) :
    NoExits r.events := by
  obtain ⟨last,body,_,events⟩ := runOutcome_events raw
  rw [events]
  unfold advanceExit at body
  refine (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalStage ProvableZdr.Gate.Proof.KfSigkill.retry_ctx)
    (P := fun u => u.current = some tid ∧ u.task? tid = some task) (E := NoExits)
    (Q := fun _ es => NoExits es) ?_ ?_ ⟨selected,found⟩ NoExits.nil body
  · intro k id start count perm kind held
    unfold StackGrowth.grow
    split <;> exact held
  · intro ctx last out held old ran
    cases st : work.stage with
    | cleanup => rw [StageEv.cleanup held.1 held.2 st ran]; exact old
    | release =>
      obtain ⟨more,ev,quiet⟩ := StageEv.release held.1 held.2 st ran
      rw [ev]
      intro pid status mem
      exact (List.mem_append.mp mem).elim (old pid status) (quiet pid status)
    | notify => exact (stage st).elim

/-- A deferred child exit can report only the group's committed status, or
the saved work status if the group has no commitment. -/
theorem exitWorkStatus {s : KernelState} {tid task work answers r st} (mi : MachineInv s) (other : tid ≠ pid1)
    (cur : s.external.current = some tid) (found : s.external.task? tid = some task)
    (raw : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (seen : Event.exit tid.toProcessId st ∈ r.events) :
    work.stage = .notify ∧ ∃ g, s.external.process? tid.toProcessId = some g ∧ st = g.groupExit.getD work.status := by
  by_cases stage : work.stage = .notify
  · obtain ⟨next,g,group,body⟩ := notifyStatus (answers := answers) mi other cur found stage
    obtain ⟨last,ran,_,events⟩ := runOutcome_events raw
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj (ran.symm.trans body))
    rw [events] at seen
    have eq := List.mem_singleton.mp seen
    exact ⟨stage,g,group,(Event.exit.inj eq).2⟩
  · exact (noNotify cur found stage raw _ _ seen).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec
