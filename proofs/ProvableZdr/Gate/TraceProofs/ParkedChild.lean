import ProvableZdr.Gate.TraceProofs.EntryEnvironment
import LinuxUserProofs.Process.ScheduleFrame
import LinuxUserProofs.VM.Context
import ProvableZdr.Gate.TraceProofs.SyscallEntry
import ProvableZdr.Gate.TraceProofs.ParentClose
import LinuxUserProofs.Process.InstructionFrame
import LinuxUserProofs.Process.ChildSpaceFields
import LinuxUserProofs.Process.SleepFrame
import LinuxUserProofs.Process.BlockFrame
import LinuxUserProofs.VM.Run

/-! The parked engine across gate instructions, syscall entry and network decisions. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUserProofs.TwoProcessFrame X86 X86Proofs X86.UserProcess

/-- Resolve the child's private resources by the parked task's IDs. The running task's
address space can be entirely different. Epoll wakeups use the network frame's file view. -/
def parkedTables (v : EngineSocketView) (c : Child) (source sink : PipeId) :=
  let k := v.machine.external
  (k.task? c.tid, k.process? c.task.process, k.space? c.task.space, k.fileTable? c.task.fileTable,
    k.fsContext? c.task.fsContext, k.fileSystem, v.file, k.pipe? source, k.pipe? sink,
    v.writer source, v.reader sink)

def parkedView (v : EngineSocketView) (c : Child) (source sink : PipeId) (file : FileContents) :=
  (parkedTables v c source sink, LinuxUserProofs.Memory.byte c.space v.machine.external.backing,
    file.read v.machine.external.backing)

/-- Gate activities whose frame follows from their input state. The instruction constructor
uses the ISA write footprint, including separation from an unmapped engine file's pages. -/
inductive ParkedActivity (gate : Tid) (c : Child) (file : FileContents) (s : KernelState) :
    Decision → Prop where
  | network (socket event) : ParkedActivity gate c file s (.network socket event)
  | schedule (active : s.external.current = some gate) : ParkedActivity gate c file s (.schedule gate)
  | timer {task entry sleep sec ns time} (found : s.external.task? gate = some task)
      (blocked : task.phase = .blocked entry (.sleep sleep)) (other : s.external.current ≠ some gate)
      (range : sec < 2^64) (observed : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
      (reached : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
      (noKvm : VM.NoKvm s.external) : ParkedActivity gate c file s (.resume gate [.value sec, .value ns])
  | interrupt {t entry sleep} (found : s.external.task? gate = some t)
      (blocked : t.phase = .blocked entry (.sleep sleep)) (other : s.external.current ≠ some gate)
      (signal : t.signalPending = true) (absolute : sleep.remainder = none) (noKvm : VM.NoKvm s.external) :
      ParkedActivity gate c file s (.resume gate [.interrupt])
  | close {t e table entry held fd answers} (site : StartupCall.Pending s gate t e)
      (number : e.context.get .rax &&& 0xffffffff = Syscalls.Files.Close.number)
      (lookup : s.external.currentFileTable? = some table)
      (gateFd : table.descriptors.get? ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = some entry)
      (opened : (s.external.openFiles.openFiles.get? entry.openFileId).isSome = true)
      (privateTable : t.fileTable ≠ c.task.fileTable)
      (tableAt : s.external.fileTable? c.task.fileTable = some c.descriptors)
      (childFd : c.descriptors.descriptors.get? fd = some held) (same : held.openFileId = entry.openFileId) :
      ParkedActivity gate c file s (.reply answers)
  | wait4 {t entry proc answers} (current : s.external.current = some gate) (found : s.external.task? gate = some t)
      (phase : t.phase = .syscall entry) (unfiltered : t.seccompFilters = [])
      (number : Engine.syscallNumber entry.context = Syscalls.Wait4.number)
      (options : (Engine.syscallArguments entry.context).arg3.setWidth 32 = 0)
      (positive : 0 < ((Engine.syscallArguments entry.context).arg1.setWidth 32).toInt)
      (group : s.external.process? ⟨((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat⟩ = some proc)
      (parent : proc.parentThread = some gate) (live : proc.exitStatus = none) :
      ParkedActivity gate c file s (.reply answers)
  | syscall {i task} (site : SyscallSite s gate task i)
      (code : CodeAt s.external s.RIP [0x0f, 0x05]) (bound : s.RIP.toNat + 2 ≤ LinuxUserProofs.Memory.userLimit) :
      ParkedActivity gate c file s (.run i)
  | instruction {i : StepInputs} {pre code effect} {task : KernelData.UserExecution s.external gate}
      (current : s.external.current = some gate) (selected : s.external.userExecution? gate = some task)
      (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
      (rule : StepEffectAt i.tsc i.pageFaultPresent pre code effect) (image : CodeIn code s)
      (admits : pre (attemptState s i.bits))
      (form : Machine.refusal (Attempt.fetch s.external) s.RIP = none)
      (apart : AvoidsSpace s.external c.space (effect (attemptState s i.bits)).components)
      (fileApart : ∀ page ∈ file.pages, ∀ off : Fin BackingStore.pageSize,
        ∀ part ∈ (effect (attemptState s i.bits)).components,
          ¬ MemoryLayout.Touches s.external part.Covers (page, off)) : ParkedActivity gate c file s (.run i)

/-- Adapt a measured release instruction to the parked-child frame using the
exact component list exposed by the release table. -/
theorem ParkedActivity.ofCertifiedRun {gate c file s inputs cs} (cert : CertifiedRun s gate inputs cs)
    (apart : AvoidsSpace s.external c.space cs)
    (fileApart : ∀ page ∈ file.pages, ∀ off : Fin BackingStore.pageSize, ∀ part ∈ cs,
      ¬ MemoryLayout.Touches s.external part.Covers (page, off)) :
    ParkedActivity gate c file s (.run inputs) := by
  cases cert with
  | @ofStepEffect task pre code effect selected ready rule image guard form =>
    exact .instruction task.selected selected ready rule image guard form apart fileApart

private theorem backing_parked {s u : KernelState} {c : Child} {f : FileContents}
    (tables : u.external = {s.external with backing := u.external.backing})
    (mem : ∀ x, LinuxUserProofs.Memory.byte c.space u.external.backing x = LinuxUserProofs.Memory.byte c.space s.external.backing x)
    (file : ∀ a n, f.read u.external.backing a n = f.read s.external.backing a n) (source sink : PipeId) :
    parkedView (engineSocketView u) c source sink f = parkedView (engineSocketView s) c source sink f := by
  have table := congrArg (fun k => parkedTables (engineSocketView {s with external := k}) c source sink) tables
  exact Prod.ext table (Prod.ext (funext mem) (funext fun a => funext (file a)))

private theorem parked_block {s : KernelState} {gate : Tid} {c : Child} {f : FileContents}
    (different : gate ≠ c.tid) (task : Task) (source sink : PipeId) :
    parkedView (engineSocketView {s with external := afterBlock (s.external.setTask gate task) gate}) c source sink f =
      parkedView (engineSocketView s) c source sink f := by
  let k := s.external.setTask gate task
  have taskEq : k.task? c.tid = s.external.task? c.tid := by simp [k, task?_setTask, different]
  unfold afterBlock
  split
  · exact congrArg (fun t => ((t, _), _, _)) taskEq
  · have refreshed : (Rseq.scheduleRefreshFor k gate).task? c.tid = s.external.task? c.tid := by
      simp [Rseq.scheduleRefreshFor, task?_modifyTask, different, taskEq]
    exact congrArg (fun t => ((t, _), _, _)) refreshed

/-- One admitted PID-1 or network decision preserves the saved child's observations.
It contributes zero edges to the frozen child observer. -/
theorem parked_activity_frame {s u : KernelState} {gate : Tid} {c : Child} {f : FileContents}
    {d events} (different : gate ≠ c.tid) (activity : ParkedActivity gate c f s d)
    (step : Engine.step P s d = .next u events) (source sink : PipeId) :
    parkedView (engineSocketView u) c source sink f = parkedView (engineSocketView s) c source sink f ∧
      ProvableZdr.Gate.Proof.ChildSink.selected c.tid ⟨s, d, u, events⟩ = false := by
  cases activity with
  | network id event =>
    exact ⟨congrArg (fun v => parkedView v c source sink f) (network_view step), rfl⟩
  | schedule active =>
    obtain ⟨rfl, _⟩ := schedule_current active step
    exact ⟨rfl, by simpa [ProvableZdr.Gate.Proof.ChildSink.selected] using different⟩
  | @timer task entry sleep sec ns time found blocked other range observed reached noKvm =>
    obtain ⟨rfl, rfl⟩ := sleep_resume_frame found blocked other range observed reached noKvm step
    exact ⟨congrArg (fun t => ((t, _), _, _)) (afterSleep_other_task _ gate c.tid task entry time different),
      by simpa [ProvableZdr.Gate.Proof.ChildSink.selected] using different⟩
  | @interrupt t entry sleep found blocked other signal absolute noKvm =>
    obtain ⟨rfl, rfl⟩ := sleep_interrupt_frame found blocked other signal absolute noKvm step
    exact ⟨congrArg (fun t => ((t, _), _, _)) (afterSleepInterrupt_other_task _ gate c.tid t entry different),
      by simpa [ProvableZdr.Gate.Proof.ChildSink.selected] using different⟩
  | @close t entry table gfd held fd answers site number lookup gateFd opened privateTable tableAt childFd same =>
    obtain ⟨rfl, _, childTable⟩ := parent_duplicate_close site number lookup gateFd opened privateTable tableAt childFd same step
    let n := ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat
    let closed := s.external.modifyFileTable t.fileTable (·.erase n)
    have task : (closed.setTask gate {t with phase := .user}).task? c.tid = s.external.task? c.tid := by
      simp [task?_setTask, different] <;> rfl
    have desc : closed.fileTable? c.task.fileTable = s.external.fileTable? c.task.fileTable :=
      childTable.trans tableAt.symm
    refine ⟨?_, by simp [ProvableZdr.Gate.Proof.ChildSink.selected, site.current, different]⟩
    exact (congrArg (fun a => ((a, _, _, closed.fileTable? c.task.fileTable, _), _, _)) task).trans
      (congrArg (fun b => ((s.external.task? c.tid, _, _, b, _), _, _)) desc)
  | wait4 current found phase unfiltered number options positive group parent live =>
    obtain ⟨_, _, rfl⟩ := wait4_block_frame current found phase unfiltered number options positive group parent live step
    exact ⟨parked_block different _ _ _, by simp [ProvableZdr.Gate.Proof.ChildSink.selected, current, different]⟩
  | @syscall i task site code bound =>
    have actual := Syscall.engineStep_syscall s gate task i site.current site.task site.user site.space
      site.ready site.lstar site.sce code bound
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
    refine ⟨?_, by simp [ProvableZdr.Gate.Proof.ChildSink.selected, site.current, different]⟩
    let caller := {task with phase := Task.Phase.syscall ⟨ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))⟩}
    have lookup : (s.external.setTask gate caller).task? c.tid = s.external.task? c.tid := by
      simp [task?_setTask, different]
    exact congrArg (fun t => ((t, _), _, _)) lookup
  | instruction current selected ready rule image admits form apart fileApart =>
    obtain ⟨v, actual, tables, mem, files⟩ := run_frame s gate _ _ selected ready rule image admits form apart
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
    exact ⟨backing_parked tables mem (files _ fileApart) source sink,
      by simp [ProvableZdr.Gate.Proof.ChildSink.selected, current, different]⟩

/-- A classified parent edge preserves the syscall MSRs and transports processor
readiness, including across a parent instruction with an arbitrary certified effect. -/
theorem parked_cpu_frame {s u : KernelState} {gate : Tid} {c : Child} {f : FileContents}
    {d events} (activity : ParkedActivity gate c f s d) (step : Engine.step P s d = .next u events) :
    (VM.ProcessorReady s → VM.ProcessorReady u) ∧ syscallControls u = syscallControls s := by
  cases activity with
  | network id event =>
    have eq : u = {s with external := u.external} :=
      congrArg (fun v => {v.machine with external := u.external}) (network_view step)
    rw [eq]
    exact ⟨fun processor => processor.external _, rfl⟩
  | schedule current =>
    rw [(schedule_current current step).1]
    exact ⟨id, rfl⟩
  | timer found blocked other range observed reached noKvm =>
    rw [(sleep_resume_frame found blocked other range observed reached noKvm step).1]
    exact ⟨fun processor => processor.external _, rfl⟩
  | interrupt found blocked other signal absolute noKvm =>
    rw [(sleep_interrupt_frame found blocked other signal absolute noKvm step).1]
    exact ⟨fun processor => processor.external _, rfl⟩
  | close site number lookup gateFd opened privateTable tableAt childFd same =>
    rw [(parent_duplicate_close site number lookup gateFd opened privateTable tableAt childFd same step).1]
    exact ⟨fun processor => processor.install _ _ _ _, rfl⟩
  | wait4 current found phase unfiltered number options positive group parent live =>
    rw [(wait4_block_frame current found phase unfiltered number options positive group parent live step).2.2]
    exact ⟨fun processor => processor.external _, rfl⟩
  | @syscall i task site code bound =>
    have actual := Syscall.engineStep_syscall s gate task i site.current site.task site.user site.space
      site.ready site.lstar site.sce code bound
    rw [(Step.Result.next.inj (step.symm.trans actual)).1]
    exact ⟨fun processor => (VM.processorReady_afterSyscall processor i.bits).external _, rfl⟩
  | instruction current selected ready rule image admits form apart fileApart =>
    obtain ⟨v, actual, after, holds⟩ := engineStep_of_stepEffect s gate _ _ selected ready rule image admits form
    rw [(Step.Result.next.inj (step.symm.trans actual)).1]
    exact ⟨fun _ => VM.ReadyToStepAt.processor after, syscallControls_fixed holds.agrees.rest⟩

end ProvableZdr.Gate.FrameProofs
