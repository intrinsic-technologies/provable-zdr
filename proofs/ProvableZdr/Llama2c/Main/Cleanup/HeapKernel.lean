import ProvableZdr.Llama2c.MapWeights.TimerFrame
import ProvableZdr.Llama2c.Basic.LowPages
import ProvableZdr.Llama2c.Game.Carry

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng

private theorem stagedAfterHeap {m k : KernelData} {tid} (was : LaunchState.Staged m tid)
    (current : m.current=some tid) (heap : KernelKept m k) : LaunchState.Staged k tid := by
  obtain ⟨t,task,phase,cur,seen,tasks⟩ := heap.tasks
  obtain rfl := Option.some.inj (cur.symm.trans current)
  obtain ⟨prior,proc,one,group,signal⟩ := was
  obtain rfl := Option.some.inj (one.found.symm.trans seen)
  have next : k.task? t=some {prior with phase} := by
    have eq := congrArg (fun list => list.get? t) tasks
    change k.task? t=(m.setTask t {prior with phase}).task? t at eq
    rw [eq,task?_setTask]; simp
  have notify := KernelKept.field_eq KernelData.notifyingChild (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) heap
  refine ⟨{prior with phase},proc,⟨next,?_,?_,one.robust,one.outsideInit,?_,
    one.modeled,one.external,notify.trans one.notifying,one.zombies.of_processes heap.processes⟩,group,signal⟩
  · unfold KernelData.process?; rw [heap.processes]; exact one.group
  · rw [tasks]; exact toList_setTask_alone one.alone
  · unfold KernelData.childrenOf; rw [heap.processes]; exact one.children

private theorem heapCurrentFs {m k : KernelData} (h : KernelKept m k) : k.currentFsContext?=m.currentFsContext? := by
  obtain ⟨task,phase,old,next⟩ := h.currentTask
  have contexts := KernelKept.field_eq KernelData.fsContexts (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
  unfold KernelData.currentFsContext? KernelData.fsContext?
  rw [old,next,contexts]
  rfl

private theorem heapTaskProcess {m k : KernelData} {tid pid} (h : KernelKept m k)
    (cur : m.current=some tid) (old : ∀ task, m.task? tid=some task → task.process=pid) :
    ∀ task, k.task? tid=some task → task.process=pid := by
  obtain ⟨task,phase,before,after_⟩ := h.currentTask
  simp only [KernelData.currentTask?,h.current,cur,Option.bind_some] at before after_
  intro next found
  obtain rfl := Option.some.inj (after_.symm.trans found)
  exact old task before

private theorem reachableOfTable {s : KernelState} {tid}
    (current : s.external.current=some tid) (quiet : ProvableZdr.Llama2c.MapWeights.TableQuiet s.external) :
    ReachableTimersQuiet s tid := by
  intro fd f st dl found target armed
  unfold descriptorFile? at found
  cases task : s.external.task? tid with
  | none => simp [task] at found
  | some t =>
    cases table : s.external.fileTable? t.fileTable with
    | none => simp [task,table] at found
    | some tab =>
      cases member : tab.descriptors[fd]? with
      | none => simp [task,table,member] at found
      | some descriptor =>
        have selected : s.external.currentFileTable?=some tab := by
          simp [KernelData.currentFileTable?,KernelData.currentTask?,current,task,table]
        have live : s.external.openFiles.openFiles[descriptor.openFileId]?=some f := by
          simpa [task,table,member,Bind.bind,Option.bind_eq_bind] using found
        have empty := quiet tab selected fd descriptor member
        simp [armedTimers,live,isArmed,target,armed] at empty

/-- The kernel carry across a wrapper that may change mappings, update its
    task's phase and expire an unreachable timer. -/
theorem kernelAfterKept {l s z} (start : KernelFacts l s) (cur : s.external.current=some l.tid)
    (frame : KernelKept s.external z.external) (sys : HeapSys z.external)
    (low : LaunchState.LowPages (Memory.space z.external)) : KernelFacts l z := by
  have kernelStore : KernelStore z :=
    ⟨sys.ready.kvm,sys.ready.noHandler,sys.space,sys.process,sys.allocated.1,sys.allocated.2,sys.files⟩
  have sockets := KernelKept.field_eq KernelData.sockets (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) frame
  obtain ⟨t,task,phase,_,found,tasks⟩ := frame.tasks
  have quiet : Quiet z.external := (start.quiet.setTask t ((start.quiet t task found).withPhase phase)).of_tasks tasks
  have timers := ProvableZdr.Llama2c.MapWeights.TimerFrame.of_heap frame
  have reachable := reachableOfTable (s:=z) (frame.current.trans cur)
    (timers.tableQuiet frame.currentFileTable (.of_reachable cur start.timers))
  refine ⟨kernelStore,Nat.le_trans timers.count start.armedBound,reachable,
    heapTaskProcess frame cur start.taskProcess,?_,?_,?_,?_,?_,?_,
    stagedAfterHeap start.staged cur frame,low,quiet⟩
  · unfold CurrentDataLimit; rw [frame.currentProcess]; exact start.dataLimit
  · rw [frame.currentProcess]; exact start.nofileLimit
  · rw [heapCurrentFs frame]; exact start.fsContext
  · exact (KernelKept.field_eq KernelData.fileSystem (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) frame).trans start.fileSystem
  · have host := KernelKept.field_eq KernelData.hostFacts (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) frame
    rw [host]; exact start.idsMapped
  · intro id; unfold KernelData.socket?; rw [sockets]; exact start.socketAbsent id

/-- Transport the kernel side of the cut through the actual allocator post.
    Unreachable timerfds can expire while the call is running. -/
theorem kernelAfterHeap {l s z o J depth request} {hc : HeapCall}
    (start : KernelFacts l s) (current : s.external.current=some l.tid) (old : HeapWF hc.E hc.H) (env : hc.E=heapEnv l)
    (from_ : hc.call.mem=s.external) (finish : z.external=o.store)
    (post : HeapPost hc o J depth request) : KernelFacts l z := by
  have frame : KernelKept s.external z.external := by rw [←from_,finish]; exact post.frame.kernel
  have sys : HeapSys z.external := by rw [finish]; exact post.sys
  have lo : Basic.LowPages (Memory.space hc.call.mem) := by rw [from_]; exact ⟨start.low.header,start.low.nonStack⟩
  have low := lo.afterHeap old post (by rw [env]; exact List.mem_cons_self)
  apply kernelAfterKept start current frame sys
  rw [finish]; exact ⟨low.header,low.nonStack⟩

end ProvableZdr.Llama2c.Main.Cleanup
