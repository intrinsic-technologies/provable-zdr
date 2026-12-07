import ProvableZdr.Llama2c.RunState.Machine.MessageFunding

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Llama2c.Main Llama2c.Main.Exit Musl.Stdio WriteRequest Pipe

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

/-- Carry the exit and pipe obligations through the actual accepted writev.
    Waking an epoll observer preserves the open descriptions reachable from
    this task and the selected file-backed mappings. -/
theorem messageEffectReady {l s t e answers r c raw k regs o}
    (vr : TravelReady l s) (p : @PipeReturned l s e r answers t)
    (post : PipeWrite.Post c 2 l.ports.sink l.tid s raw k t.external regs o) :
    TravelReady l t ∧ armedCount t.external=armedCount s.external := by
  let effect := post.effect
  have src := post.current
  have phase := post.phase
  have current := effect.memory.1.trans src
  obtain ⟨task,mode,found,_,_,eq⟩ := post.phase
  have base : s.external.task? l.tid=some task := by
    simpa only [KernelData.task?, effect.memory.2.1] using found
  have now : t.external.task? l.tid=some {task with phase:=mode} := by rw [eq,task?_setTask,ite_eq_left rfl]
  have look (fd) : descriptorFile? t l.tid fd=descriptorFile? {s with external:=k} l.tid fd := by
    unfold descriptorFile?; dsimp only;rw [now,found,eq];rfl
  have prior (fd) : descriptorFile? {s with external:=k} l.tid fd=descriptorFile? s l.tid fd := by
    cases effect <;> first | rfl | exact wakeLookup vr.safe _ fd
  have tree : k.fileSystem=s.external.fileSystem := by cases effect <;> rfl
  have real : t.external.fileSystem=s.external.fileSystem := by rw [eq];exact tree
  have bytes : t.external.backing=s.external.backing := (phase.memory current).2.trans effect.memory.2.2.2.2.1
  have selected : t.external.currentSpace?=s.external.currentSpace? := (phase.memory current).1.trans effect.memory.2.2.2.2.2.2
  have space : Memory.space t.external=Memory.space s.external := congrArg (·.getD {}) selected
  have maps : t.external.spaces=s.external.spaces := by rw [eq];exact effect.memory.2.2.1
  have one : OnlyTask {s with external:=k} l.tid := by
    intro id task found
    apply vr.only id task;simpa only [KernelData.task?,effect.memory.2.1] using found
  have safe : Safe l.initial t l.tid l.ports := by
    refine ⟨p.completions,⟨real.trans vr.safe.files.1,?_⟩,fun fd f hit => vr.safe.opened fd f (((look fd).trans (prior fd)) ▸ hit),
      ?_,p.ttys,p.bounded vr.safe.bounded⟩
    · intro pg mem off hi;rw [bytes];exact vr.safe.files.2 pg mem off hi
    · intro a sp hit mapping
      cases Option.some.inj (hit.symm.trans now)
      exact vr.safe.mapped task sp base (by simpa only [KernelData.space?,maps] using mapping)
  have exit : LinuxUserProofs.VM.ExitReady k l.tid := by cases effect <;> first | exact vr.exit | exact readyAfterWrite vr.exit _ _
  refine ⟨⟨safe,exit.phaseChanged phase,phase.onlyTask (m:={s with external:=k}) (m':=t) one,?_,?_,?_⟩,phase.armedCount.trans effect.timers⟩
  · intro task hit;cases Option.some.inj (hit.symm.trans now);exact vr.owner task base
  · intro id;rw [eq];cases effect <;> exact vr.absent id
  · intro x mp pg hit wr back;change pg∉t.external.fileSystem.pages;rw [real];rw [space] at hit;exact vr.files x mp pg hit wr back

end ProvableZdr.Llama2c.RunState.Machine
