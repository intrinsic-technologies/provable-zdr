import ProvableZdr.Gate.Proof.MachineProcs
import LinuxUserProofs.Process.NetworkFrame
import ProvableZdr.Gate.LinuxLemmas.Fvpl

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

private theorem lookup_epolls (files : OpenFileTable) (update : Epoll.State → Epoll.State)
    (id : OpenFileId) (test : OpenFile → Bool)
    (stable : ∀ (file : OpenFile) a b, test {file with target := .epoll a} = test {file with target := .epoll b}) :
    ((files.mapEpolls update).openFiles.get? id).any test = (files.openFiles.get? id).any test := by
  simp only [OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  cases found : files.openFiles[id]? with
  | none => rfl
  | some file =>
    obtain ⟨target,offset,status⟩ := file
    cases target <;> first | rfl | exact stable ⟨.external,offset,status⟩ _ _

/-- Network delivery can edit sockets and epoll ready lists. Every blocked
task still finds the same kind of open description, including a KVM vCPU. -/
theorem network_step {s u : KernelState} {id event log child}
    (step : Engine.step P s (.network id event) = .next u log)
    (old : Facts s.external child) : Facts u.external child := by
  obtain ⟨socket,found,enabled⟩ := network_enabled_of_step step
  rw [(EngineProjection.network_step found enabled step).1]
  apply LinuxLemmas.Fvpl.networkResult_preserves (P := fun k => Facts k child) _ _ _ old
  intro k sid f source
  have blocked : (LinuxLemmas.Fvpl.networkUpdate k sid f).taskWaitValid = k.taskWaitValid := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact source.domain.of_domains (fun _ m => m) (fun _ m => m)
  · have validTasks := source.tasks
    unfold KernelData.tasksValid at validTasks ⊢
    rw [blocked]
    exact validTasks
  · exact source.groups
  · exact source.fork.of_tables rfl rfl rfl
  · exact source.parents.of_processes rfl
  · exact source.leaders.of_tables rfl
  · simpa [LinuxLemmas.Fvpl.networkUpdate,KernelData.modifySocket] using source.noNotification
  · exact source.initParent.of_processes rfl
  · exact source.waits.of_tasks rfl

end ProvableZdr.Gate.Proof.Procs
