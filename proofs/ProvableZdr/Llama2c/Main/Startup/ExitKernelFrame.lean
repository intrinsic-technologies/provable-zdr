import ProvableZdr.Llama2c.Musl.Stdio.ExitKeep
import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor
import ProvableZdr.Llama2c.ReadCheckpoint.MappedFile
import ProvableZdr.Llama2c.Calls.OpenReply

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.ReadCheckpoint
open Mmap.MmapFile ReadCheckpoint.Mmap
set_option maxRecDepth 10000

/-- The process can still exit when a filesystem or mapping operation
    leaves the selected task, task and process tables, and reaping state fixed. -/
theorem exitKeepTables {a b : KernelData} (tasks : b.tasks=a.tasks) (cur : b.current=a.current)
    (procs : b.processes=a.processes) (notify : b.notifyingChild=a.notifyingChild)
    (host : b.hostFacts=a.hostFacts) (sockets : b.sockets=a.sockets := by rfl) : ExitKeep a b := by
  intro tid h
  obtain ⟨q,pos,t,p,alone,fresh⟩ := h
  have lookup (id : Tid) : b.task? id=a.task? id := congrArg (fun x => x.get? id) tasks
  have current : b.currentTask?=a.currentTask? := by
    simp only [KernelData.currentTask?,cur,funext lookup]
  refine ⟨fun u found => ⟨(q u (current ▸ found)).1,(q u (current ▸ found)).2.of_tasks tasks⟩,pos,t,p,?_,fresh⟩
  refine ⟨(lookup _).trans alone.found,?_,tasks ▸ alone.alone,alone.robust,?_,?_,alone.modeled,
    notify.trans alone.notifying,alone.zombies.of_processes procs⟩
  · unfold KernelData.process?; rw [procs]; exact alone.group
  · simpa only [ExitNamespaceReady,KernelData.process?,host,procs] using alone.namespaceReady
  · unfold KernelData.childrenOf; rw [procs]; exact alone.children

private theorem exitKeepTask {k : KernelData} {t task next} (found : k.task? t=some task)
    (quiet : CurrentQuiet k → CurrentQuiet (k.setTask t next)) (proc : next.process=task.process)
    (robust : next.robustHead=task.robustHead) : ExitKeep k (k.setTask t next) := by
  intro tid h
  obtain ⟨q,pos,old,p,alone,fresh⟩ := h
  obtain rfl := eq_of_task?_alone alone.alone found
  cases Option.some.inj (alone.found.symm.trans found)
  refine ⟨quiet q,pos,next,p,?_,fresh⟩
  refine ⟨by simp [task?_setTask],?_,toList_setTask_alone alone.alone,robust.trans alone.robust,?_,
    alone.children,alone.modeled,alone.notifying,alone.zombies.of_processes rfl⟩
  · change k.process? next.process=some p
    rw [proc]; exact alone.group
  · rw [proc]; exact alone.namespaceReady

theorem exitKeepClearTid {a b : KernelData} {t ptr} (set : ClearChildTidSet a b t ptr) : ExitKeep a b := by
  have quiet := set.currentQuiet
  obtain ⟨task,found,rfl⟩ := set
  exact exitKeepTask found quiet rfl rfl

private theorem exitKeepPhase {a : KernelData} {t task} (phase : Task.Phase)
    (cur : a.current=some t) (found : a.task? t=some task) : ExitKeep a (a.setTask t {task with phase}) := by
  apply exitKeepTask (next:={task with phase}) found _ rfl rfl
  have was : a.currentTask?=some task := by simp [KernelData.currentTask?,cur,found]
  have now : (a.setTask t {task with phase}).currentTask?=some {task with phase} := by
    simp [KernelData.currentTask?,cur,task?_setTask]
  intro q u hit
  cases Option.some.inj (hit.symm.trans now)
  refine ⟨(q _ was).1.withPhase _,?_⟩
  intro t' task' found'
  rw [task?_setTask] at found'
  split at found'
  · cases found'; exact (q _ was).2 t task found
  · exact (q _ was).2 t' task' found'

theorem heapExitKeep {a b : KernelData} (h : KernelKept a b) : ExitKeep a b := by
  obtain ⟨t,u,phase,cur,found,tasks⟩ := h.tasks
  have notify := KernelKept.field_eq KernelData.notifyingChild (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
  have host := KernelKept.field_eq KernelData.hostFacts (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
  have sockets := KernelKept.field_eq KernelData.sockets (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
  exact (exitKeepPhase phase cur found).trans (exitKeepTables tasks h.current h.processes notify host sockets)

theorem wrapperExitKeep {a b : KernelData} {t W} (h : Musl.CallsKeptApart a b t id W)
    (cur : a.current=some t) (quiet : NoArmedTimer a) : ExitKeep a b := by
  obtain ⟨u,ph,found,eq⟩ := keptQuiet h quiet
  rw [eq]
  exact (exitKeepPhase ph cur found).trans (ExitKeep.backing _ _)

theorem openExitKeep {a b : KernelData} {token ckpt tok val}
    (r : OpenEntry.Returned a token ckpt tok val b) : ExitKeep a b := by
  rcases r with ⟨_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩ <;> exact exitKeepTables rfl rfl rfl rfl rfl rfl

theorem mmapExitKeep {a : Activation} {o rs} (ready : FileReady a) (post : fileSpec.post a o rs) :
    ExitKeep a.caller.mem o.store := by
  obtain ⟨t,s,_,_,_,cur,_,before,_,effect,_,_,_,after_,_⟩ := post
  have first := wrapperExitKeep before cur ready.noTimer
  have active := before.current.trans cur
  obtain ⟨_,_,_,entry⟩ := keptQuiet before ready.noTimer
  have quiet : NoArmedTimer s.external := entry ▸ ready.noTimer
  obtain ⟨task,_,_,_,src,choice,_,_,rfl⟩ := effect
  let k := (chosenEffect s.external task.space src.file.file choice).kernel
  obtain ⟨opened,_,tasks,sel,procs,_⟩ := chosen_fields src task.space choice
  have next : NoArmedTimer k := fun id f st dl at_ => quiet id f st dl (opened ▸ at_)
  have effect : ExitKeep s.external k := by
    apply exitKeepTables tasks sel procs ?_ ?_ ?_
    · have fixed := congrArg KernelData.notifyingChild (chosen_keep src task.space choice)
      exact fixed
    · have fixed := congrArg KernelData.hostFacts (chosen_keep src task.space choice)
      exact fixed
    · have fixed := congrArg KernelData.sockets (chosen_keep src task.space choice)
      exact fixed
  exact (first.trans effect).trans (wrapperExitKeep after_ (sel.trans active) next)

end ProvableZdr.Llama2c.Main.Startup
