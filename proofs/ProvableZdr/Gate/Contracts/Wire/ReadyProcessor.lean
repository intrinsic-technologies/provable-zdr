import ProvableZdr.Gate.Contracts.Wire.ReadyWrapper
import ProvableZdr.Gate.Contracts.Wire.Entry
import LinuxUserProofs.VM.Run
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- Between syscall issue and its first reply, accepted decisions leave the
processor unchanged. The external kernel data can evolve. -/
private theorem pending_cpu {s u d es task entry} (current : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (other : ∀ ans, d ≠ .reply ans) (step : Engine.step P s d = .next u es) :
    u = {s with external := u.external} := by
  cases d with
  | reply ans => exact (other ans rfl).elim
  | run i => rw [VM.engine_run_pending i current found phase] at step; contradiction
  | resume tid ans => rw [VM.engine_resume_pending tid ans current found phase] at step; contradiction
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current current found (.inr ⟨entry,phase⟩)] at step
      cases (Step.Result.next.inj step).1
      rfl
    · rw [VM.engine_schedule_other_pending current found phase eq] at step; contradiction
  | trigger file answers =>
    rcases VM.engine_trigger_every P s file answers with reject | ⟨_,_,_,_,_,_,_,ran,_⟩
    · rw [reject] at step; contradiction
    · cases (Step.Result.next.inj (step.symm.trans ran)).1
      rfl
  | network id event =>
    have v := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    exact congrArg (fun t : KernelState => {t with external := u.external}) v
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    simp only [Engine.step] at step
    repeat' first | contradiction | split at step
    cases step
    rfl

private theorem pending_path_cpu {s tail t task entry} (path : DispatcherPath s tail t)
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (first : ∀ e ∈ tail, ∀ ans, e.decision ≠ .reply ans) :
    t = {s with external := t.external} := by
  induction path with
  | nil => rfl
  | @cons s d u es rest t run _ _ ih =>
    obtain ⟨cur,lookup,_⟩ := pending_nonreply_frame current found phase (first _ List.mem_cons_self) run
    have head := pending_cpu current found phase (first _ List.mem_cons_self) run
    have tail := ih cur lookup (fun e mem => first e (List.mem_cons_of_mem _ mem))
    exact tail.trans (congrArg (fun z : KernelState => {z with external := t.external}) head)

/-- Installing a completed entry requires the ordinary instruction readiness
of its issuing user state and the processor state at the time of return. -/
private theorem completed_ready {s r : KernelState} (src : ReadyToStepAt 0 true s)
    (cpu : VM.ProcessorReady r) (value : BitVec 64) (k : KernelData) :
    ReadyToStepAt 0 true (VM.returned r (Syscall.entryOf s) value k) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  let ctx := (Syscall.entryOf s).complete value
  have flags : ctx.RFLAGS = BitVec.and s.RFLAGS (~~~(0x10000 : BitVec 64)) := by
    change (Syscall.entryOf s).returnPoint.rflags &&& _ = _
    rw [Syscall.entryOf_returnPoint]; rfl
  have valid : Machine.Profile.validSegments ctx = true := by
    have seg : Machine.Profile.validSegments (Machine.ThreadContext.capture s) = true := src.model.valid
    simp only [Machine.Profile.validSegments,Bool.and_eq_true,and_assoc] at seg ⊢
    obtain ⟨_,_,data,bases,_⟩ := seg
    rw [show ctx.CS = Machine.userCodeSegment from rfl, show ctx.SS = Machine.userStackSegment from rfl]
    exact ⟨by decide,by decide,data,bases,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have tf : Prelude.RFLAGS.TrapFlagClear ctx.RFLAGS := by
    constructor
    rw [flags,Syscall.tf_and_not_rf]; exact src.ready.tf.tf
  have rf : Prelude.RFLAGS.ResumeFlagClear ctx.RFLAGS := by
    constructor
    rw [flags]; exact Syscall.rf_clear _
  have ac : ctx.RFLAGS.AC = 0 := by
    rw [flags,Syscall.ac_and_not_rf]; exact src.model.ac
  exact ⟨⟨flatCode64_of_validSegments _ valid,cpu.efer,cpu.cr4,cpu.debug,cpu.aet⟩,
    ⟨cpu.event,cpu.active,src.ready.sti,src.ready.movss,src.ready.singleStep,src.ready.taskSwitch,
      src.ready.breakpoint,src.ready.busLock,tf,rf,rfl,cpu.msr⟩,
    @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData r _
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ cpu.features,
    ⟨valid,cpu.efer.lma,cpu.efer.lme,ac,cpu.cr0Value,cpu.cr4Value,rfl,cpu.debug.value,cpu.supported⟩⟩

/-- A recorded issue at 0x40016e and its first socket-only return restore a
ready user processor at the wrapper RET across the intervening decisions. -/
theorem ready_reply_processor {pre t j v issueEvents delay r w z replyEvents answers}
    (inv : Invariant installed (pre ++ ⟨t,.run j,v,issueEvents⟩ :: delay) r w)
    (active : Control.selected t) (ip : t.RIP = 0x40016e)
    (first : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a)
    {caller : KernelData.PendingSyscall r.external pid1} {value output final}
    (pending : r.external.pendingSyscall? pid1 = some caller)
    (ran : Syscalls.execute r.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok ⟨.returns value,final,output⟩)
    (socket : final = {r.external with sockets := final.sockets}) (refresh : caller.task.rseqNotify = false)
    (step : Engine.step P r (.reply answers) = .next z replyEvents) :
    LinuxUserProofs.VM.SyscallSetup z ∧ ReadyToStepAt 0 true z ∧ caller.entry.returnPoint.rip = 0x400170 := by
  let issue : Edge := ⟨t,.run j,v,issueEvents⟩
  obtain ⟨wt,arch⟩ := inv.prefix pre.length issue (by simp [issue])
  have src : Invariant installed pre t wt := by simpa [issue] using arch
  obtain ⟨issued,path⟩ := last_segment (e := issue) inv.reached
  obtain ⟨task,found,expected⟩ := wire_syscall_entry src active (.inr ip) j
  obtain ⟨eq,empty⟩ := Step.Result.next.inj (issued.symm.trans expected)
  change v = _ at eq
  let ent := Syscall.entryOf (attemptState t j.bits)
  let waiting := {task with phase := Task.Phase.syscall ent}
  have cur : v.external.current = some pid1 := eq ▸ active.1
  have lookup : v.external.task? pid1 = some waiting := by rw [eq]; simp [Syscall.pending,task?_setTask,waiting,ent,Syscall.entryOf]
  have hold : waiting.phase = .syscall ent := rfl
  have same : r = {v with external := r.external} := pending_path_cpu path cur lookup hold first
  obtain ⟨_,rlookup,_⟩ := pending_before_reply path cur lookup hold first
  have old : r.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have fields := Option.some.inj (rlookup.symm.trans old)
  have entry : caller.entry = ent := Task.Phase.syscall.inj ((Cleanup.phase_of_pending caller).symm.trans (fields ▸ hold))
  have present : final.task? pid1 = some caller.task := by rw [socket]; exact old
  have quiet : ∀ a, final.task? pid1 = some a → a.signalPending = false ∧ a.rseqNotify = false := by
    intro a look
    obtain rfl := Option.some.inj (present.symm.trans look)
    exact ⟨inv.endpoint.pid1Quiet.not_pending old,refresh⟩
  obtain ⟨c,returned,_⟩ := returning_reply_state pending (inv.endpoint.pid1Process.seccomp caller) ran rfl quiet step
  have ctask : caller.task = c.task := Option.some.inj (present.symm.trans (Option.get_mem c.present))
  have cent : c.entry = caller.entry := Task.Phase.syscall.inj
    ((Cleanup.phase_of_pending c).symm.trans (ctask ▸ Cleanup.phase_of_pending caller))
  obtain ⟨atRet,atPC⟩ : z = VM.returned r ent value z.external ∧ ent.returnPoint.rip = 0x400170 := by
    constructor
    · rw [returned]
      change VM.returned r c.entry value _ = _
      rw [cent,entry]; rfl
    · change (Syscall.entryOf _).returnPoint.rip = _
      rw [Syscall.entryOf_returnPoint]
      change t.RIP + 2 = _
      rw [ip]; rfl
  have machine := src.endpoint.refined.machine
  have start : ReadyToStepAt 0 true t := (machine.gateAt active (ip ▸ (by decide)) (ip ▸ (by decide))).ready
    (ip ▸ (by decide +kernel)) ({} : StepInputs)
  have processor : VM.ProcessorReady r := by
    have cpu : VM.ProcessorReady {v with external := r.external} := by
      rw [eq]
      exact (VM.processorReady_afterSyscall (VM.ReadyToStepAt.processor start) j.bits).external _
    exact same ▸ cpu
  have setup : VM.SyscallSetup r := by
    have hs := machine.syscall active
    constructor
    · calc r.IA32_LSTAR = v.IA32_LSTAR := by have h := congrArg (fun z : KernelState => z.IA32_LSTAR) same; exact h
           _ = _ := eq ▸ hs.lstar
    · calc r.IA32_EFER.SCE = v.IA32_EFER.SCE := by have h := congrArg (fun z : KernelState => z.IA32_EFER.SCE) same; exact h
           _ = _ := eq ▸ hs.sce
  refine ⟨?_,?_,entry ▸ atPC⟩
  · exact atRet ▸ (show VM.SyscallSetup (VM.returned r ent value z.external) from ⟨setup.lstar,setup.sce⟩)
  · have atIssue : ReadyToStepAt 0 true (attemptState t j.bits) := start.attemptState _
    exact atRet ▸ completed_ready atIssue processor value _

end ProvableZdr.Gate.Contracts.Wire
