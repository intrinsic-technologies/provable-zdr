import ProvableZdr.Llama2c.ReadCheckpoint.ExitResources
import ProvableZdr.Llama2c.Musl.Stdio.Heap

namespace ProvableZdr.Llama2c.ReadCheckpoint.ExitProcess
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng

theorem kept {m k ws} (fr : KeptBytes m k ws) : ExitProcess m → ExitProcess k := by
  obtain ⟨b,rfl⟩ := fr.eq; exact tables rfl rfl rfl rfl rfl rfl

private theorem beforePhase {a : KernelData} {next : Task} {id : Tid}
    {tid : Tid} (active : CallsTaskEntry (a.setTask id next) tid) : CallsTaskEntry a tid := by
  refine ⟨active.current,?_⟩
  intro other u present
  by_cases same : id=other
  · subst other; exact active.alone id next (by simp [task?_setTask])
  · exact active.alone other u (by simpa only [task?_setTask,ite_eq_right same] using present)

theorem setPhase {a : KernelData} {tid task} (cur : a.current=some tid) (found : a.task? tid=some task)
    (ph : Task.Phase) (h : ExitProcess a) : ExitProcess (a.setTask tid {task with phase:=ph}) := by
  intro id active
  have before := beforePhase active
  have sameId : tid=id := before.alone tid task found
  subst id
  obtain ⟨quiet,positive,old,p,only,fresh⟩ := h tid before
  cases Option.some.inj (only.found.symm.trans found)
  refine ⟨?_,positive,{task with phase:=ph},p,
    ⟨by simp [task?_setTask],only.group,toList_setTask_alone only.alone,only.robust,
      only.namespaceReady,only.children,only.modeled,only.notifying,only.zombies.of_processes rfl⟩,fresh⟩
  exact CurrentQuiet.setTask cur ((quiet.task cur found).withPhase ph)

theorem phase {m k tid} (change : PhaseChanged m k tid) (cur : m.current=some tid) : ExitProcess m → ExitProcess k := by
  obtain ⟨t,ph,found,_,_,rfl⟩ := change
  exact setPhase cur found ph

theorem heap {m k : KernelData} (frame : KernelKept m k) (h : ExitProcess m) : ExitProcess k := by
  obtain ⟨tid,t,ph,cur,found,tasks⟩ := frame.tasks
  apply tables tasks frame.current frame.processes _ _ _ (setPhase cur found ph h)
  · change k.notifyingChild=m.notifyingChild
    exact frame.field_eq KernelData.notifyingChild (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · change k.hostFacts.nestedPidNamespace=m.hostFacts.nestedPidNamespace
    exact frame.field_eq (fun k => k.hostFacts.nestedPidNamespace) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · change k.sockets = m.sockets
    exact frame.field_eq KernelData.sockets (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end ProvableZdr.Llama2c.ReadCheckpoint.ExitProcess
