import ProvableZdr.Llama2c.Main.Exit.AcceptedWrite

namespace ProvableZdr.Llama2c.Main.Exit

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls Pipe

private theorem wakeLookup {l : Launch} {s : KernelState} (safe : Safe l.initial s l.tid l.ports)
    (q : LinuxUser.Pipe) (fd : DescriptorNumber) :
    descriptorFile? {s with external := afterWrite s.external l.ports.sink q} l.tid fd = descriptorFile? s l.tid fd := by
  have lookup (x : KernelState) :
      descriptorFile? x l.tid fd = (descriptionId? x l.tid fd).bind x.external.openFiles.openFiles.get? := by
    cases task : x.external.task? l.tid with
    | none => simp [descriptorFile?,descriptionId?,task]
    | some t =>
      cases table : x.external.fileTable? t.fileTable with
      | none => simp [descriptorFile?,descriptionId?,task,table]
      | some tbl => cases sel : tbl.descriptors[fd]? <;> simp [descriptorFile?,descriptionId?,task,table,sel]
  rw [lookup,lookup]
  change (descriptionId? s l.tid fd).bind (afterWrite s.external l.ports.sink q).openFiles.openFiles.get? = _
  cases sel : descriptionId? s l.tid fd with
  | none => rfl
  | some id =>
    simp only [Option.bind_some]
    simp only [afterWrite,KernelData.notifyPipeReaders,OpenFileTable.mapEpolls,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
    cases orig : s.external.openFiles.openFiles[id]? with
    | none => rfl
    | some ofile =>
      have prev : descriptorFile? s l.tid fd = some ofile := by
        rw [lookup,sel,Option.bind_some,Std.TreeMap.get?_eq_getElem?,orig]
      rcases safe.opened fd ofile prev with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨hp,_⟩
      · simp [hp,OpenTarget.testEpoll]
      · simp [hp,OpenTarget.testEpoll]
      · rcases hp with hp | hp <;> simp [hp,OpenTarget.testEpoll]

/-- The accepted stdout reply leaves the next shutdown instruction safe and the
sole task ready to exit, even when the sink wakes an inherited epoll instance. -/
theorem afterFlush {l : Launch} {s t : KernelState} {e as n r}
    (pending : PendingPipe l s e) (safe : Safe l.initial s l.tid l.ports)
    (ready : ExitReady s.external l.tid) (only : OnlyTask s l.tid)
    (owner : ∀ task, s.external.task? l.tid = some task → task.process = l.tid.toProcessId)
    (absent : ∀ id, s.external.socket? id = none)
    (returned_ : @PipeReturned l s e r as t) (result : FlushReturned l s t e as n) :
    Safe l.initial t l.tid l.ports ∧ ExitReady t.external l.tid ∧ OnlyTask t l.tid ∧
      (∀ task, t.external.task? l.tid = some task → task.process = l.tid.toProcessId) ∧
      (∀ id, t.external.socket? id = none) ∧ armedCount t.external = armedCount s.external := by
  obtain ⟨v,k,task,selected,_,store,rfl,_⟩ := result
  obtain ⟨_,⟨old,found,phase⟩,_⟩ := pending
  have sameTask := Option.some.inj (found.symm.trans selected)
  subst old
  have same : k.tasks = s.external.tasks := by rcases store with rfl | ⟨q,rfl⟩ <;> rfl
  have now : k.task? l.tid = some task := by simpa only [KernelData.task?,same] using selected
  have ret : PhaseChanged k (k.setTask l.tid {task with phase := .user}) l.tid :=
    ⟨task,.user,now,by simp [Task.heldWait,phase],rfl,rfl⟩
  have resumed : (k.setTask l.tid {task with phase := .user}).task? l.tid = some {task with phase := .user} := by
    simp [task?_setTask]
  have refs : ∀ fd, descriptorFile? (returned s e v (k.setTask l.tid {task with phase := .user})) l.tid fd =
      descriptorFile? s l.tid fd := by
    intro fd
    have held : descriptorFile? (returned s e v (k.setTask l.tid {task with phase := .user})) l.tid fd =
        descriptorFile? {s with external := k} l.tid fd := by
      simp only [descriptorFile?,returned,task?_setTask,↓reduceIte,now]; rfl
    rcases store with rfl | ⟨q,rfl⟩
    · exact held
    · exact held.trans (wakeLookup safe q fd)
  refine ⟨⟨returned_.completions,?_,fun fd f hf => safe.opened fd f ((refs fd) ▸ hf),?_,
    returned_.ttys,returned_.bounded safe.bounded⟩,?_,?_,?_,?_,?_⟩
  · rcases store with rfl | ⟨q,rfl⟩ <;> exact safe.files
  · intro u space hit present
    obtain rfl := Option.some.inj (hit.symm.trans resumed)
    apply safe.mapped task space selected
    rcases store with rfl | ⟨q,rfl⟩ <;> exact present
  · apply ExitReady.phaseChanged _ ret
    rcases store with rfl | ⟨q,rfl⟩
    · exact ready
    · exact readyAfterWrite ready _ _
  · apply ret.onlyTask (m := {s with external := k})
    intro id u f
    exact only id u (by simpa only [KernelData.task?,same] using f)
  · intro u hit
    obtain rfl := Option.some.inj (hit.symm.trans resumed)
    exact owner task selected
  · rcases store with rfl | ⟨q,rfl⟩ <;> exact absent
  · change armedCount (k.setTask l.tid {task with phase := .user}) = _
    rw [ret.armedCount]
    rcases store with rfl | ⟨q,rfl⟩
    · rfl
    · exact armedCount_mapEpolls {s.external with pipes := s.external.pipes.insert l.ports.sink q} _

end ProvableZdr.Llama2c.Main.Exit
