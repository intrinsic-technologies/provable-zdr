import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Backing
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Mallocng Spec Spec.Llama2c Composition

private theorem safeAfterTimers {initial s : KernelState} {tid ports a b}
    (hist : TimersExpired a b) (before : Safe initial {s with external:=a} tid ports) :
    Safe initial {s with external:=b} tid ports := by
  induction hist with
  | refl => exact before
  | expire time found kind armed rest ih => exact ih (safeAfterExpiry _ time before found kind)

private theorem pipeAfterTimers {l : Launch} {s : KernelState} {a b}
    (hist : TimersExpired a b) (before : PipeFrame l {s with external:=a}) :
    PipeFrame l {s with external:=b} := by
  induction hist with
  | refl => exact before
  | expire time found kind armed rest ih => exact ih (pipeFrameAfterExpiry _ time before found kind)

/-- Move the timers in a heap frame back to its entry phase. This lets the
stdio and safety proofs replay exactly the same timer history. -/
private theorem kernelAfterTimers {entry now : KernelState} {tid}
    (cur : entry.external.current=some tid) (kernel : KernelKept entry.external now.external) :
    ∃ (g : KernelData) (task : Task), ∃ phase spaces backing,
      TimersExpired entry.external g ∧ g.task? tid=some task ∧
      {now.external with spaces,backing}=g.setTask tid {task with phase} ∧
      g.tasks=entry.external.tasks ∧ g.spaces=entry.external.spaces ∧
      g.fileSystem=entry.external.fileSystem ∧ g.backing=entry.external.backing := by
  obtain ⟨t,task,phase,k,select,found,history,same,_,_⟩ := kernel
  obtain rfl := Option.some.inj (select.symm.trans cur)
  let restore := fun (q : KernelData) => {entry.external with openFiles:=q.openFiles,time:=q.time}
  have replay : TimersExpired entry.external (restore k) :=
    history.mapKernel restore (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm,rfl⟩)
  have phaseEq : k=(restore k).setTask t {task with phase} :=
    congrArg (fun q : KernelData => {q with openFiles:=k.openFiles,time:=k.time}) (timers_rest history)
  exact ⟨restore k,task,phase,k.spaces,k.backing,replay,found,same.trans phaseEq,rfl,rfl,rfl,rfl⟩

/-- A heap prefix may change the calling task's phase, its spaces and its backing.
Replay the certified expiries on the entry first, then transport the phase and memory. -/
theorem heapSafeAtPhase {initial entry now : KernelState} {tid ports} (cur : entry.external.current=some tid)
    (before : Safe initial entry tid ports) (kernel : KernelKept entry.external now.external)
    (active : UserOrSyscall now tid) (files : FileSystemUnchanged entry now)
    (mapping : MappedOnly entry now tid ports.model) : Safe initial now tid ports := by
  obtain ⟨g,task,phase,spaces,backing,replay,found,same,tasks,spacesEq,tree,bytes⟩ :=
    kernelAfterTimers cur kernel
  let ghost := {entry with external:=g}
  have safe : Safe initial ghost tid ports := safeAfterTimers (s:=entry) replay before
  apply safeAtPhase (entry:=ghost) found same active _ _ safe
  · change now.external.fileSystem=g.fileSystem ∧ _
    exact ⟨files.1.trans tree.symm,by simpa only [ghost,tree,bytes] using files.2⟩
  · simpa only [MappedOnly,ghost,KernelData.task?,KernelData.space?,tasks,spacesEq] using mapping

theorem heapPipeAtPhase {l : Launch} {entry now : KernelState} (cur : entry.external.current=some l.tid)
    (before : PipeFrame l entry) (kernel : KernelKept entry.external now.external) : PipeFrame l now := by
  obtain ⟨g,task,phase,spaces,backing,replay,found,same,_,_,_,_⟩ := kernelAfterTimers cur kernel
  let ghost := {entry with external:=g}
  have frame : PipeFrame l ghost := pipeAfterTimers (s:=entry) replay before
  have file := descriptorsAtPhase (entry:=ghost) (now:=now) found same
  have lookup := congrArg (fun q : KernelData => q.task? l.tid) same
  change now.external.task? l.tid=(g.setTask l.tid {task with phase}).task? l.tid at lookup
  rw [task?_setTask,ite_eq_left rfl] at lookup
  have tables : now.external.fileTables=g.fileTables := by
    have eq := congrArg KernelData.fileTables same
    exact eq
  have ident (fd : DescriptorNumber) : descriptionId? now l.tid fd=descriptionId? ghost l.tid fd := by
    simp [descriptionId?,ghost,lookup,found,KernelData.fileTable?,tables]
  have pipes : now.external.pipes=g.pipes := by
    have eq := congrArg KernelData.pipes same
    exact eq
  have descriptions : now.external.openFiles=g.openFiles := by
    have eq := congrArg KernelData.openFiles same
    exact eq
  refine ⟨(file _).trans frame.stdin,(file _).trans frame.stdout,(file _).trans frame.stderr,
    fun fd h => (ident fd).trans (frame.identities fd h),?_,?_,?_,?_⟩
  · simpa only [KernelData.pipe?,pipes] using frame.source
  · simpa only [KernelData.pipeHasWriter,descriptions] using frame.closed
  · simpa only [KernelData.pipe?,pipes] using frame.sink
  · simpa only [KernelData.pipeHasReader,descriptions,KernelData.pipe?,pipes] using frame.reader

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
