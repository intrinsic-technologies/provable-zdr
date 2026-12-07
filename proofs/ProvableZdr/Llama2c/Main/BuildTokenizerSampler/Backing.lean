import ProvableZdr.Spec.Llama2c.Statements
import LinuxUserProofs.Step.Tasks

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open LinuxUser LinuxUserPrelude LinuxUserProofs Spec Spec.Llama2c

/-- Every assignment in these main blocks changes only backing bytes. The
file-page proof is local to the instruction and composes with the launch prefix. -/
theorem safeBacking {initial x y : KernelState} {tid ports}
    (before : Safe initial x tid ports)
    (store : y.external = {x.external with backing := y.external.backing})
    (files : ∀ pg ∈ x.external.fileSystem.pages, ∀ off, off < BackingStore.pageSize →
      y.external.backing.read pg off = x.external.backing.read pg off) : Safe initial y tid ports := by
  refine ⟨?_, ⟨(congrArg KernelData.fileSystem store).trans before.files.1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro t task h
    apply before.completions t task
    rwa [store] at h
  · intro pg h off valid
    exact (files pg (before.files.1 ▸ h) off valid).trans (before.files.2 pg h off valid)
  · intro fd f h
    apply before.opened fd f
    unfold descriptorFile? at h ⊢
    rwa [store] at h
  · intro task space ht hs
    rw [store] at ht hs
    exact before.mapped task space ht hs
  · intro t
    have same : ttyWritten initial y t = ttyWritten initial x t := by unfold ttyWritten; rw [store]; rfl
    exact same.trans (before.ttys t)
  · have same : pipeBytes y ports.sink = pipeBytes x ports.sink := by unfold pipeBytes; rw [store]; rfl
    exact same ▸ before.bounded

/-- A phase change by malloc keeps the same file table for the selected task.
The reply may also have replaced address spaces and touched new backing pages. -/
theorem descriptorsAtPhase {entry now : KernelState} {tid task phase spaces backing}
    (found : entry.external.task? tid = some task)
    (same : {now.external with spaces := spaces, backing := backing} =
      entry.external.setTask tid {task with phase}) (fd : DescriptorNumber) :
    descriptorFile? now tid fd = descriptorFile? entry tid fd := by
  have lookup := congrArg (fun k : KernelData => k.task? tid) same
  change now.external.task? tid = (entry.external.setTask tid {task with phase}).task? tid at lookup
  rw [LinuxUserProofs.task?_setTask, ite_eq_left rfl] at lookup
  have tables := congrArg KernelData.fileTables same
  have files := congrArg KernelData.openFiles same
  change now.external.fileTables = entry.external.fileTables at tables
  change now.external.openFiles = entry.external.openFiles at files
  simp [descriptorFile?, lookup, found, KernelData.fileTable?, tables, files]

def UserOrSyscall (now : KernelState) (tid : Tid) :=
  ∃ t, now.external.task? tid=some t ∧ (t.phase=.user ∨ ∃ e, t.phase=.syscall e)

/-- An admitted allocator reply keeps the standard descriptors, output queue
and immutable file contents while its own mappings and task phase may change. -/
theorem safeAtPhase {initial entry now : KernelState} {tid task phase spaces backing} {ports : Ports}
    (found : entry.external.task? tid = some task)
    (same : {now.external with spaces := spaces, backing := backing} =
      entry.external.setTask tid {task with phase})
    (active : UserOrSyscall now tid) (files : FileSystemUnchanged entry now)
    (mapping : MappedOnly entry now tid ports.model) (before : Safe initial entry tid ports) :
    Safe initial now tid ports := by
  have tasks := congrArg KernelData.tasks same
  have sameSink : pipeBytes now ports.sink = pipeBytes entry ports.sink := by
    unfold pipeBytes
    have samePipe := congrArg (fun k : KernelData => k.pipe? ports.sink) same
    change now.external.pipe? ports.sink=entry.external.pipe? ports.sink at samePipe
    rw [samePipe]
  refine ⟨?_,⟨files.1.trans before.files.1,?_⟩,?_,?_,?_,sameSink ▸ before.bounded⟩
  · intro j u hu
    have look : now.external.task? j=(entry.external.setTask tid {task with phase}).task? j :=
      congrArg (fun ts => ts.get? j) tasks
    rw [look,task?_setTask] at hu
    by_cases id : tid=j
    · subst j; rw [ite_eq_left rfl] at hu; cases hu
      obtain ⟨current,found',active⟩ := active
      rw [look,task?_setTask,ite_eq_left rfl] at found'; cases found'
      refine ⟨(before.completions _ _ found).1,?_,?_⟩
      · rintro e w blocked; rcases active with user|⟨sys,call⟩ <;> simp_all
      · rintro e w interrupted; rcases active with user|⟨sys,call⟩ <;> simp_all
    · rw [ite_eq_right id] at hu; exact before.completions _ _ hu
  · intro p hp j bound
    exact (files.2 p (before.files.1 ▸ hp) j bound).trans (before.files.2 p hp j bound)
  · intro fd f hf
    apply before.opened fd f
    rwa [descriptorsAtPhase found same] at hf
  · intro t' sp ht hs
    obtain ⟨regions,code⟩ := mapping t' sp ht hs
    refine ⟨regions,?_⟩
    intro addr mp mapped exec
    obtain ⟨u,q,mp',hu,hq,at_,allowed⟩ := code addr mp mapped exec
    exact (before.mapped u q hu hq).2 addr mp' at_ allowed
  · intro j
    have eq := congrArg (fun k : KernelData => k.tty? j) same
    change now.external.tty? j = entry.external.tty? j at eq
    simpa only [ttyWritten,eq] using before.ttys j

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
