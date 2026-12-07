import ProvableZdr.Gate.TraceProofs.Replay
import LinuxUserProofs.Process.AttemptPair
import LinuxUserProofs.Process.FileEndPair
import LinuxUserProofs.Process.FatalTrap
import LinuxUserProofs.Step.Growth.Kill
import LinuxUserProofs.VM.UserMemory

/-! Dispatch a paired instruction attempt through the engine and the frozen observer. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.EngineProjection

/-- Observations at the end of a generated attempt, before storing a pending syscall.
The selected spaces must actually exist so the kernel can recover both callers. -/
structure RunView (tid : Tid) (left right : PipeId) (j s : KernelState) : Prop where
  cpu : ThreadContext.capture j = ThreadContext.capture s
  sink : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right
  current : j.external.current = s.external.current
  phase : (j.external.task? tid).map Task.phase = (s.external.task? tid).map Task.phase
  pages : ∃ a b rho, j.external.currentSpace? = some a ∧ s.external.currentSpace? = some b ∧
    ChildSpace rho a b j.external.backing s.external.backing

private theorem user_phase {tid : Tid} {k : KernelData} (r : KernelData.UserExecution k tid) :
    (k.task? tid).map Task.phase = some .user := by
  rw [TaskAt.lookup r.toTaskAt]
  have user := r.user
  cases h : r.toTaskAt.task.phase <;> simp_all [Task.Phase.isUser]

theorem RunView.caller {tid left right j s} (rel : RunView tid left right j s)
    (ref : KernelData.UserExecution j.external tid) :
    ∃ caller, s.external.userExecution? tid = some caller := by
  have selected := rel.current.symm.trans ref.selected
  obtain ⟨_, b, _, _, mapped, _⟩ := rel.pages
  have user := rel.phase.symm.trans (user_phase ref)
  cases found : s.external.task? tid with
  | none => simp [found] at user
  | some task =>
    have phase : task.phase = .user := by simpa [found] using user
    have access : s.external.space? task.space = some b := by
      simpa only [KernelData.currentSpace?, KernelData.currentTask?, selected, Option.bind_some, found] using mapped
    obtain ⟨caller, h, _⟩ := userExecution?_of selected found phase (by simp [access])
    exact ⟨caller, h⟩

def enteredSyscall (s : KernelState) {tid : Tid} (ref : KernelData.UserExecution s.external tid) : KernelState :=
  {s with external := s.external.setTask tid {ref.task with phase := .syscall ⟨ThreadContext.capture s⟩}}

theorem RunView.enter {tid left right j s} (rel : RunView tid left right j s)
    (jr : KernelData.UserExecution j.external tid) (sr : KernelData.UserExecution s.external tid) :
    RunView tid left right (enteredSyscall j jr) (enteredSyscall s sr) := by
  refine ⟨rel.cpu, rel.sink, rel.current, ?_, ?_⟩
  · change ((j.external.setTask tid {jr.task with phase := .syscall ⟨ThreadContext.capture j⟩}).task? tid).map Task.phase =
        ((s.external.setTask tid {sr.task with phase := .syscall ⟨ThreadContext.capture s⟩}).task? tid).map Task.phase
    simp only [task?_setTask, ite_true, Option.map_some, rel.cpu]
  · obtain ⟨a,b,rho,l,r,pair⟩ := rel.pages
    refine ⟨a,b,rho, ?_, ?_, pair⟩
    · exact (VM.currentSpace_setTask _ _ jr.task {jr.task with phase := .syscall ⟨ThreadContext.capture j⟩} jr.selected (TaskAt.lookup jr.toTaskAt) rfl).trans l
    · exact (VM.currentSpace_setTask _ _ sr.task {sr.task with phase := .syscall ⟨ThreadContext.capture s⟩} sr.selected (TaskAt.lookup sr.toTaskAt) rfl).trans r

theorem run_observation {tid left right j s u v} (i : StepInputs)
    (jr : KernelData.UserExecution j.external tid) (sr : KernelData.UserExecution s.external tid)
    (ctx : ThreadContext.capture j = ThreadContext.capture s)
    (before : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right)
    (after : RunView tid left right u v) :
    SameChildStep tid left right ⟨j, .run i, u, []⟩ ⟨s, .run i, v, []⟩ := by
  refine ⟨rfl, ?_, rfl, before, after.sink, user_phase jr, user_phase sr, ctx⟩
  change (s.external.current == some tid) = true
  simp [sr.selected]

/-- A delivered trap on a registered task of the selected process.
Joint and solo processes can have different parent and group bookkeeping. -/
structure TrapSite (s : KernelState) (tid : Tid) where
  caller : KernelData.TaskAt s.external tid
  registered : s.external.taskAt? tid = some caller
  proc : Process
  group : s.external.process? caller.task.process = some proc
  leader : caller.task.process = tid.toProcessId

def fatalExitEvents (tid : Tid) (sig : Nat) (retired : Bool) : List Event :=
  if retired then [.exit tid.toProcessId (.killed sig true)] else []

/-- The real kernel outcome of a default-fatal signal. The fast solo exit may
already have emitted the child exit while the joint kernel schedules its cleanup. -/
def FatalOutcome {s : KernelState} {tid : Tid} (site : TrapSite s tid)
    (sig : Nat) (retired : Bool) (next : KernelData) : Prop :=
  Syscalls.runOutcome (s.external.clearUnkillable site.caller.task.process) []
    (Syscalls.Exit.fatal site.caller.task.process (.killed sig true)) =
      .ok ⟨.exits, next, fatalExitEvents tid sig retired⟩

/-- Local kernel facts for deferred cleanup. A distinct live gate suffices in the
joint kernel. In the solo kernel a nonzero clear-child-tid address also suffices. -/
structure DeferredTrap {s : KernelState} {tid : Tid} (site : TrapSite s tid) (trap : Trap) : Prop where
  phase : site.caller.task.phase = .trapped trap
  quiet : site.caller.task.signalPending = false
  members : s.external.threadsInOrder site.caller.task.process = [(tid,site.caller.task)]
  ordinary : tid.toProcessId ≠ .namespaceInit
  deferred : 1 < s.external.tasks.size ∨ site.caller.task.clearChildTid ≠ 0

def TrapSite.queued {s : KernelState} {tid : Tid} (site : TrapSite s tid) (sig : Nat) : KernelData :=
  queuedTrap s.external tid site.caller.task site.proc (.killed sig true)

theorem DeferredTrap.outcome {s tid} {site : TrapSite s tid} {trap} (h : DeferredTrap site trap) (sig : Nat) :
    FatalOutcome site sig false (site.queued sig) ∧ (site.queued sig).pipes = s.external.pipes := by
  have reset : s.external.clearUnkillable site.caller.task.process = s.external := by
    simp [KernelData.clearUnkillable, site.leader, h.ordinary]
  have outside : site.caller.task.process.requireNotGlobalInit s.external.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, site.leader, h.ordinary]
  constructor
  · unfold FatalOutcome
    rw [reset]
    exact fatal_trap_deferred h.phase h.quiet site.group h.members outside h.deferred _
  · exact (queued_trap site.proc (.killed sig true) h.phase h.quiet).2.1

private theorem fatal_run {s a : KernelState} {tid i trap sig retired next}
    {r : KernelData.UserExecution s.external tid} (registered : s.external.userExecution? tid = some r)
    (attempt : Attempt.run P s r i = .trap trap a) (site : TrapSite a tid)
    (route : trapRoute a site.caller.task trap = .ok sig)
    (defaulted : Engine.forcedHandler site.proc site.caller.task sig = none) (fatal : FatalOutcome site sig retired next) :
    Engine.step P s (.run i) = .next {a with external := next} (.trap tid trap :: fatalExitEvents tid sig retired) := by
  rw [engineStep_trap r.selected registered attempt site.registered,
    trapped_default site.caller site.group P trap i.failingFrameGrowths route defaulted]
  unfold FatalOutcome at fatal
  rw [fatal]

/-- Pair an actual child run ending in an unhandled trap. The page relation and the
mapped file facts select the same gap or signal on either kernel. A completed fatal
route emits matching trap events even when the two kernels retire on different turns. -/
theorem paired_fatal_dispatch {tid left right j s a b i trap sig jret sret jk sk}
    {jr : KernelData.UserExecution j.external tid} {sr : KernelData.UserExecution s.external tid}
    (joint : j.external.userExecution? tid = some jr) (solo : s.external.userExecution? tid = some sr)
    (ctx : Machine.ThreadContext.capture j = Machine.ThreadContext.capture s)
    (sink : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right)
    (ja : Attempt.run P j jr i = .trap trap a) (sa : Attempt.run P s sr i = .trap trap b)
    (jb : TrapSite a tid) (sb : TrapSite b tid) {rho jsp ssp}
    (pages : ChildSpace rho jsp ssp a.external.backing b.external.backing)
    (files : MappedFileEnds jsp a.external b.external)
    (jl : a.external.space? jb.caller.task.space = some jsp)
    (sl : b.external.space? sb.caller.task.space = some ssp)
    (stopped : Machine.ThreadContext.capture a = Machine.ThreadContext.capture b)
    (signal : trapRoute a jb.caller.task trap = .ok sig)
    (jdefault : Engine.forcedHandler jb.proc jb.caller.task sig = none)
    (sdefault : Engine.forcedHandler sb.proc sb.caller.task sig = none)
    (jexit : FatalOutcome jb sig jret jk) (sexit : FatalOutcome sb sig sret sk)
    (after : Llama2c.pipeBytes {a with external := jk} left = Llama2c.pipeBytes {b with external := sk} right) :
    let je : Edge := ⟨j,.run i,{a with external := jk},.trap tid trap :: fatalExitEvents tid sig jret⟩
    let se : Edge := ⟨s,.run i,{b with external := sk},.trap tid trap :: fatalExitEvents tid sig sret⟩
    Engine.step P j je.decision = .next je.after je.events ∧
      Engine.step P s se.decision = .next se.after se.events ∧ SameChildStep tid left right je se := by
  intro je se
  have same := pages.trapRoute files jl sl stopped trap
  refine ⟨fatal_run joint ja jb signal jdefault jexit, fatal_run solo sa sb (same.symm.trans signal) sdefault sexit,
    rfl, ?_, ?_, sink, after, user_phase jr, user_phase sr, ctx⟩
  · change (s.external.current == some tid) = true
    simp [sr.selected]
  · let keep : Event → Bool := fun ev => match ev with
      | .exit pid _ => pid != tid.toProcessId
      | _ => true
    change (.trap tid trap :: fatalExitEvents tid sig jret).filter keep =
      (.trap tid trap :: fatalExitEvents tid sig sret).filter keep
    cases jret <;> cases sret <;> simp [fatalExitEvents, keep]

end ProvableZdr.Gate.FrameProofs
