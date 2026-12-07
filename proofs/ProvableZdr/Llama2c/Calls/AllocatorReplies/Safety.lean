import ProvableZdr.Llama2c.Calls.AllocatorReplies.AfterReply
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapTimers
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open X86Proofs X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Mallocng.ScratchDepth.Interior Llama2c.Main

/-- Memory policy and pipe safety to carry across one physical allocator invocation. -/
structure PhysicalFacts (l : Launch) (s : KernelState) : Prop where
  safe : Safe l.initial s l.tid l.ports
  pipe : PipeFrame l s
  space : SpaceFacts l.ports.model s.external
  apart : Basic.Space.FilesApart s.external

theorem PhysicalFacts.entry {l : Launch} {s : KernelState} (safe : Safe l.initial s l.tid l.ports)
    (pipe : PipeFrame l s) (kernel : KernelStore s) (current : s.external.current=some l.tid) :
    PhysicalFacts l s := by
  obtain ⟨sp,found,ok⟩ := kernel.space
  exact ⟨safe,pipe,⟨RegionFiles.ofMapped safe.mapped current ⟨_,found⟩,
    by simpa only [Memory.space,found,Option.getD_some,Basic.Space.RegionsOk] using ok,
    ⟨kernel.allocatedFiles,kernel.allocatedMappings⟩⟩,kernel.filesApart⟩

theorem PhysicalFacts.backing {l : Launch} {s z : KernelState} (src : PhysicalFacts l s)
    (store : z.external={s.external with backing:=z.external.backing})
    (files : FileSystemUnchanged s z) (allocated : Basic.Space.Allocated z.external) (apart : Basic.Space.FilesApart z.external) :
    PhysicalFacts l z := by
  have sp : Memory.space z.external=Memory.space s.external := by rw [store]; rfl
  exact ⟨BuildTokenizerSampler.safeBacking src.safe store files.2,BuildTokenizerSampler.pipeFrameBacking src.pipe store,
    ⟨sp.symm ▸ src.space.regions,sp.symm ▸ src.space.ordered,allocated⟩,apart⟩

theorem PhysicalFacts.phase {l : Launch} {s z : KernelState} (src : PhysicalFacts l s)
    (cur : s.external.current=some l.tid) (change : PhaseChanged s.external z.external l.tid)
    (active : BuildTokenizerSampler.UserOrSyscall z l.tid) : PhysicalFacts l z := by
  have kept := Mallocng.KernelKept.of_phase change cur
  obtain ⟨space,backing⟩ := change.memory cur
  have same : Memory.space z.external=Memory.space s.external := congrArg (fun a : Option AddressSpace => a.getD {}) space
  obtain ⟨task,ph,found,_,_,hz⟩ := change
  have tree : z.external.fileSystem=s.external.fileSystem := by rw [hz]; rfl
  have files : FileSystemUnchanged s z := ⟨tree,fun _ _ _ _ => by rw [backing]⟩
  have mapping : MappedOnly s z l.tid l.ports.model := by
    intro t sp ht hs
    rw [hz,task?_setTask,ite_eq_left rfl] at ht
    cases ht
    have old : s.external.space? task.space=some sp := by simpa only [hz,KernelData.space?,KernelData.setTask] using hs
    exact ⟨(src.safe.mapped task sp found old).1,fun _ m at_ ex => ⟨task,sp,m,found,old,at_,ex⟩⟩
  exact ⟨BuildTokenizerSampler.heapSafeAtPhase cur src.safe kept active files mapping,BuildTokenizerSampler.heapPipeAtPhase cur src.pipe kept,
    ⟨same.symm ▸ src.space.regions,same.symm ▸ src.space.ordered,
      ⟨fun p hp => by rw [backing]; exact src.space.allocated.files p (tree ▸ hp),
       fun x p off at_ => by rw [backing]; exact src.space.allocated.mapped x p off (same ▸ at_)⟩⟩,
    by simpa only [Basic.Space.FilesApart,same,tree] using src.apart⟩

theorem MemoryPhase.pipe {l : Launch} {s z : KernelState} (frame : PipeFrame l s)
    (change : MemoryPhase l.tid s.external z.external) : PipeFrame l z := by
  obtain ⟨task,ph,found,same⟩ := change
  have desc := BuildTokenizerSampler.descriptorsAtPhase (entry:=s) (now:=z) found same
  have lookup := congrArg (fun q : KernelData => q.task? l.tid) same
  change z.external.task? l.tid=(s.external.setTask l.tid {task with phase:=ph}).task? l.tid at lookup
  rw [task?_setTask,ite_eq_left rfl] at lookup
  have tables : z.external.fileTables=s.external.fileTables := by have e := congrArg KernelData.fileTables same; exact e
  have ids (fd : DescriptorNumber) : descriptionId? z l.tid fd=descriptionId? s l.tid fd := by
    simp [descriptionId?,lookup,found,KernelData.fileTable?,tables]
  have pipes : z.external.pipes=s.external.pipes := by have e := congrArg KernelData.pipes same; exact e
  have opens : z.external.openFiles=s.external.openFiles := by have e := congrArg KernelData.openFiles same; exact e
  refine ⟨(desc _).trans frame.stdin,(desc _).trans frame.stdout,(desc _).trans frame.stderr,
    fun fd h => (ids fd).trans (frame.identities fd h),?_,?_,?_,?_⟩
  · simpa only [KernelData.pipe?,pipes] using frame.source
  · simpa only [KernelData.pipeHasWriter,opens] using frame.closed
  · simpa only [KernelData.pipe?,pipes] using frame.sink
  · simpa only [KernelData.pipeHasReader,opens,KernelData.pipe?,pipes] using frame.reader

theorem PhysicalFacts.reply {l : Launch} {i x y answers} (src : PhysicalFacts l x.machine)
    (tid : i.tid=l.tid) (state : WalkState i x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply answers)=.next y []) : PhysicalFacts l y.machine := by
  obtain ⟨changed,frame,apart⟩ := atReply state go src.space
  rw [tid] at changed
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task,found,user⟩ := run.user
    rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
  | pending _ _ call every _ _ _ =>
    rcases (every _ _ _ call).every answers with rej|⟨z,t,step,run,_,_⟩
    · rw [rej] at go; contradiction
    rw [go] at step; cases step
    obtain ⟨_,sp,_,sel⟩ := pending_space call.agrees call.pending
    have cur := call.pending.current.trans (congrArg some tid)
    have old : MappedOnly x.machine x.machine l.tid l.ports.model := fun task q ht hq =>
      ⟨(src.safe.mapped task q ht hq).1,fun _ m hm ex => ⟨task,q,m,ht,hq,hm,ex⟩⟩
    obtain ⟨task,_,found,_,_⟩ := call.pending.entry
    have hsp : x.machine.external.space? task.space=some sp := by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,call.pending.current,Option.bind_some,found] using sel
    have maps := frame.toMemoryReply.mappedOnly old cur (run.current.trans (congrArg some tid)) ⟨task,sp,tid ▸ found,hsp⟩
    have pipes := changed.pipe src.pipe
    obtain ⟨saved,ph,source,hz⟩ := changed
    obtain ⟨after_,there,user⟩ := run.user
    exact ⟨BuildTokenizerSampler.safeAtPhase source hz ⟨after_,tid ▸ there,.inl user⟩ frame.files maps src.safe,
      pipes,frame.facts,apart src.apart⟩

end ProvableZdr.Llama2c.Calls.AllocatorReplies
