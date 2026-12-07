import ProvableZdr.Gate.Proof.Machine.Extra.ForkStack
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkMemory
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import LinuxUserProofs.Process.ScheduleFrame

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup X86.Helpers X86.Machine

/-- Both return contexts restore the same processor controls. The child's
zero return and the parent's TID differ only in a general-purpose register. -/
private theorem ready_fork_return {s : KernelState} {entry : SyscallEntry} {value : BitVec 64}
    (parent : Machine.ThreadContext.capture s = entry.complete value) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (k : KernelData) :
    ReadyToStepAt i.tsc i.pageFaultPresent { (entry.complete 0).installUser s with external := k } := by
  letI : Bindings := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  have fixed : fixedPart ({ (entry.complete 0).installUser s with external := k } : KernelState) =
      fixedPart s := by
    calc
      _ = fixedPart ({ (entry.complete value).installUser s with external := k } : KernelState) := rfl
      _ = fixedPart ({ (Machine.ThreadContext.capture s).installUser s with external := k } : KernelState) := by rw [parent]
      _ = fixedPart s := by
        change fixedPart {s with CPL := 3, Next_IP := s.RIP, external := k} = fixedPart s
        rw [← VM.ReadyToStepAt.cpl ready]
        rfl
  exact ReadyToStep.of_fixedPart_model ready fixed (userModeReady_of_fixedPart ready.model fixed)

/-- The first switch restores the zero return of the parked fork child.
The parent's matching return provides the CPL and syscall controls. -/
private theorem ready_at_fork_switch {h m w u tid es} (mid : Invariant installed h m w)
    (machine : MachineInv m) {entry : SyscallEntry} {v : BitVec 64}
    (on : Control.selected m) (ctx : Machine.ThreadContext.capture m = entry.complete v)
    (ret : entry.returnPoint.rip.toNat = 0x400216) (other : tid ≠ pid1)
    {task : Task} (found : m.external.task? tid = some task)
    (parked : task.phase = .parked (entry.complete 0)) (quiet : task.signalPending = false)
    (group : (m.external.process? task.process).bind (·.groupExit) = none)
    (switch : Engine.step P m (.schedule tid) = .next u es) :
    u.RIP.toNat = 0x400216 ∧ (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent u) ∧
      VM.SyscallSetup u ∧ stackPtr u = entry.context.get .rsp ∧
      (∀ next, u.external.task? tid = some next → next.signalPending = false) ∧ taskResume? u tid = some (live u) ∧
      u.regValue .rbx = entry.context.get .rbx := by
  have parentPC : m.RIP.toNat = 0x400216 := (congrArg (fun c : Machine.ThreadContext => c.RIP.toNat) ctx).trans ret
  have gate := mid.endpoint.refined.machine.gateAt on (by omega) (by omega)
  obtain ⟨parent,_,_⟩ := mid.endpoint.refined.machine.user on
  have atParent := TaskAt.lookup parent.toTaskAt
  have frames := TwoProcessFrame.schedule_user_switch (Ne.symm other) on.1 atParent
    (Procs.user_of_isUser parent.user) found parked quiet (machine.childCalls.rseq _ _ atParent)
    (machine.childCalls.refresh machine.procs.choose_spec.tasks atParent)
    (machine.childCalls.refresh machine.procs.choose_spec.tasks found) group switch
  have afterPC : u.RIP.toNat = 0x400216 := (congrArg (fun st : KernelState => st.RIP.toNat) frames.installed).trans ret
  refine ⟨afterPC,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [frames.installed]
    exact ready_fork_return ctx i (gate.ready (by rw [parentPC]; decide) i) _
  · rw [frames.installed]
    exact (mid.endpoint.refined.machine.syscall on).install _ _ _ _
  · rw [frames.installed]
    exact Census.syscallComplete_rsp entry 0
  · intro next hit
    cases Option.some.inj (frames.active.symm.trans hit)
    exact quiet
  · have selected : u.external.current = some tid := congrArg KernelData.current frames.tables
    simp [taskResume?,live,frames.active,selected,Machine.ThreadContext.capture]
  · rw [frames.installed]
    exact Vector.getElem_set_ne (by decide) (by decide) (by decide)

/-- The fork and the earlier instructions have the archived physical source
facts used to recover the dispatcher's actual stack pointer. -/
def ForkSources (h : List Edge) : Prop := ∀ {pre e tail}, h = pre ++ e :: tail → MachineInv e.before ∧
    ParentBssValid e.before.external ∧ PendingForkAt e.before ∧
    ChildTrack rules pre e.before ∧ PriorTransfers pre

/-- The child is still parked at its fork return while PID 1 remains selected.
Network events and repeated selections of the current task may interleave. -/
inductive ForkParked (tid : Tid) : List Edge → KernelState → Prop where
  | reply {h b m a ev args} :
      (Edge.mk b (.reply a) m ev).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩ →
      ForkParked tid (h ++ [⟨b,.reply a,m,ev⟩]) m
  | current {h s u picked es} : ForkParked tid h s → s.external.current = some picked →
      ForkParked tid (h ++ [⟨s,.schedule picked,u,es⟩]) u
  | network {h s u id event es} : ForkParked tid h s →
      ForkParked tid (h ++ [⟨s,.network id event,u,es⟩]) u

private def ParkedReturn (tid : Tid) (m : KernelState) : Prop :=
  1 < tid.val ∧ ForkMemory m tid ∧ ∃ entry : SyscallEntry, ∃ v task,
    Control.selected m ∧ Machine.ThreadContext.capture m = entry.complete v ∧
    entry.returnPoint.rip.toNat = 0x400216 ∧ (entry.context.get .rsp).toNat = 0x4479c8 ∧ entry.context.get .rbx = 0x44e040 ∧
    m.external.task? tid = some task ∧ task.phase = .parked (entry.complete 0) ∧
    task.signalPending = false ∧ (m.external.process? tid.toProcessId).bind Process.groupExit = none

private theorem ForkParked.return_state {h m w tid} (span : ForkParked tid h m)
    (inv : Invariant installed h m w) (prior : ForkSources h) : ParkedReturn tid m := by
  induction span generalizing w with
  | @reply pre b m a ev args seen =>
    let f : Edge := ⟨b,.reply a,m,ev⟩
    obtain ⟨v,atFork⟩ := inv.prefix pre.length f (by simp [f])
    have before : Invariant installed pre b v := by simpa [f] using atFork
    have forkStep := (last_segment inv.reached).1
    obtain ⟨call,pending,nr,_,_⟩ := Contracts.Attempt.call_reply (e := f) rfl seen
    have nr' : Engine.syscallNumber call.entry.context = 57 := BitVec.toNat_inj.mp nr.symm
    obtain ⟨mi,bss,prepared,_,transfers⟩ := prior (pre := pre) (e := f) (tail := []) rfl
    have slot := pending_fork_stack before mi transfers (fun e member => by
      obtain ⟨front,tail,cut⟩ := List.append_of_mem member
      exact (prior (pre := front) (e := e) (tail := tail ++ [f]) (by simp [cut,f])).1) call nr'
    obtain ⟨copy,clear⟩ := forkCopies_quiet_of_reply before mi pending nr' forkStep seen
    obtain ⟨task,_,_,found,parked,_⟩ := copy.tables
    obtain ⟨value,_,_,_,_,_,_,on,ctx⟩ := fork_return_state before mi pending nr' forkStep
    obtain ⟨_,atCall,issued⟩ := pendingSyscall_lookup call
    exact ⟨copy.bounds.1,forkMemory_of_reply before mi bss forkStep seen copy.bounds.1,call.entry,value,task,on,ctx,
      (prepared _ _ atCall issued nr').2.1,slot,BitVec.toNat_inj.mp (prepared _ _ atCall issued nr').1,found,parked,clear task found⟩
  | @current h s u picked es span sel ih =>
    let e : Edge := ⟨s,.schedule picked,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    have held := ih before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have same : u = s := (Procs.schedule_current_identity sel (last_segment inv.reached).1).1
    exact same ▸ held
  | @network h s u id event es span ih =>
    let e : Edge := ⟨s,.network id event,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    obtain ⟨lo,mem,entry,value,t,on,ctx,pc,sp,bx,found,parked,quiet,group⟩ :=
      ih before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have step : Engine.step P s (.network id event) = .next u es := (last_segment inv.reached).1
    have view := EngineProjection.network_view step
    obtain ⟨tasks,_,_,cur,_,_⟩ := network_child_tables step
    have processes : u.external.processes = s.external.processes :=
      congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.processes) view
    have cpu : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s :=
      congrArg (fun v : EngineProjection.EngineSocketView => Machine.ThreadContext.capture v.machine) view
    refine ⟨lo,mem.network step,entry,value,t,?_,cpu.trans ctx,pc,sp,bx,?_,parked,quiet,?_⟩
    · simpa only [Control.selected,KernelData.task?,tasks,cur] using on
    · simpa only [KernelData.task?,tasks] using found
    · simpa only [KernelData.process?,processes] using group

/-- The positive fork and first child selection agree on the observed TID,
with any number of intervening parent re-selections and network events. -/
def FirstForkSwitch (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  ∃ pre mid es, h = pre ++ [⟨mid,.schedule tid,s,es⟩] ∧ ForkParked tid pre mid

/-- The actual fork image and parent CPU state suffice for the child's first
RET, including the absence of both pending signals and a group exit. -/
private theorem FirstForkSwitch.context {h s w tid} (inv : Invariant installed h s w) (prior : ForkSources h)
    (suffix : FirstForkSwitch h s tid) :
    s.RIP.toNat = 0x400216 ∧ ForkMemory s tid ∧
      (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent s) ∧ VM.SyscallSetup s ∧ stackPtr s = 0x4479c8 ∧
      (∀ next, s.external.task? tid = some next → next.signalPending = false) ∧ taskResume? s tid = some (live s) ∧ s.regValue .rbx = 0x44e040 := by
  obtain ⟨pre,m,es,rfl,span⟩ := suffix
  let e : Edge := ⟨m,.schedule tid,s,es⟩
  obtain ⟨v,old⟩ := inv.prefix pre.length e (by simp [e])
  have mid : Invariant installed pre m v := by simpa [e] using old
  have mi := (prior (pre := pre) (e := e) (tail := []) rfl).1
  obtain ⟨lo,memory,entry,value,t,on,ctx,ret,slot,bx,found,parked,quiet,group⟩ :=
    span.return_state mid (fun {front f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
  have other : tid ≠ pid1 := by intro eq; subst tid; contradiction
  have step := (last_segment inv.reached).1
  obtain ⟨pc,ready,setup,stack,quietAfter,resume,restored⟩ := ready_at_fork_switch mid mi on ctx ret other found parked quiet
    (mi.procs.choose_spec.leaders tid t found ▸ group) step
  exact ⟨pc,memory.schedule mi step,ready,setup,stack.trans (BitVec.toNat_inj.mp slot),quietAfter,resume,restored.trans bx⟩

theorem FirstForkSwitch.base {h s w tid} (inv : Invariant installed h s w) (prior : ForkSources h)
    (suffix : FirstForkSwitch h s tid) : s.regValue .rbx = 0x44e040 :=
  (suffix.context inv prior).2.2.2.2.2.2.2

theorem FirstForkSwitch.resumed {h s w tid} (inv : Invariant installed h s w) (prior : ForkSources h)
    (suffix : FirstForkSwitch h s tid) :
    s.RIP.toNat = 0x400216 ∧ ForkMemory s tid ∧
      (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent s) ∧ VM.SyscallSetup s ∧ stackPtr s = 0x4479c8 ∧
      (∀ next, s.external.task? tid = some next → next.signalPending = false) ∧ taskResume? s tid = some (live s) := by
  obtain ⟨pc,memory,ready,setup,stack,quiet,resume,_⟩ := suffix.context inv prior
  exact ⟨pc,memory,ready,setup,stack,quiet,resume⟩

theorem FirstForkSwitch.state {h s w tid} (inv : Invariant installed h s w) (prior : ForkSources h)
    (suffix : FirstForkSwitch h s tid) :
    s.RIP.toNat = 0x400216 ∧ ForkMemory s tid ∧
      (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent s) ∧ VM.SyscallSetup s ∧ stackPtr s = 0x4479c8 ∧
      ∀ next, s.external.task? tid = some next → next.signalPending = false := by
  obtain ⟨pc,memory,ready,setup,stack,quiet,_⟩ := suffix.resumed inv prior
  exact ⟨pc,memory,ready,setup,stack,quiet⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
