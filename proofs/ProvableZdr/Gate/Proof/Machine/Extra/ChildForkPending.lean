import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkPrefix
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupReply
import ProvableZdr.Gate.Contracts.Wire.ReadyProcessor
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup

/-- The selected child has no pending signal at this fork/dup prefix. -/
def ChildSignalClear (s : KernelState) (tid : Tid) : Prop :=
  ∀ t, s.external.task? tid = some t → t.signalPending = false

theorem ChildSignalClear.of_tasks {s u : KernelState} {tid} (clear : ChildSignalClear s tid)
    (tasks : u.external.tasks = s.external.tasks) : ChildSignalClear u tid :=
  fun t found => clear t ((congrArg (fun m => m.get? tid) tasks).symm.trans found)

/-- Physical resources held across the first dup2 issue, including the readiness
of the actual saved context for either a successful or a failed return. -/
def FirstDupPending (s : KernelState) (tid : Tid) : Prop :=
  ForkMemory s tid ∧ VM.SyscallSetup s ∧ ∃ call : KernelData.PendingSyscall s.external tid,
    s.external.pendingSyscall? tid = some call ∧ Engine.syscallNumber call.entry.context = 33 ∧
    call.entry.returnPoint.rip = 0x400192 ∧ call.entry.context.get .rsp = 0x4479c8 ∧ call.entry.context.get .rbx = 0x44e040 ∧ call.task.signalPending = false ∧
    ∀ v k, ReadyToStepAt 0 true (VM.returned s call.entry v k)

/-- The shared dup2 SYSCALL saves the live wrapper and its actual child stack.
This applies at all three descriptor stages. -/
theorem pending_dup_of_issue {s u tid i es} (owner : KernelData.UserExecution s.external tid)
    (memory : ForkMemory s tid) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (setup : VM.SyscallSetup s) (pc : s.RIP = 0x400190)
    (num : (Engine.syscallNumber (Machine.ThreadContext.capture s)).toNat = 33)
    (slot : stackPtr s = 0x4479c8) (base : s.regValue .rbx = 0x44e040)
    (quiet : owner.task.signalPending = false) (code : CodeAt s.external s.RIP [0x0f,0x05])
    (step : Engine.step P s (.run i) = .next u es) : FirstDupPending u tid ∧ StatusReads tid s u := by
  have source := TaskAt.lookup owner.toTaskAt
  have model := Syscall.engineStep_syscall s tid owner.task i owner.selected source
    (Procs.user_of_isUser owner.user) owner.spacePresent ready setup.lstar setup.sce code (by rw [pc]; decide)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans model)
  let u := Syscall.pending s tid owner.task i.bits
  let e := Syscall.entryOf (attemptState s i.bits)
  let t := {owner.task with phase := Task.Phase.syscall e}
  have current : u.external.current = some tid := owner.selected
  have hit : u.external.task? tid = some t := by simp [u,t,e,Syscall.pending,Syscall.entryOf,task?_setTask]
  obtain ⟨call,atCall,task,entry⟩ := pendingSyscall?_of current hit (show t.phase = .syscall e from rfl)
  constructor
  rotate_left
  · intro i
    change taskByte u tid (0x451094 + i.val) = _
    simp only [taskByte,hit,source,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine ⟨memory.of_tables rfl rfl ?_,⟨setup.lstar,setup.sce⟩,call,atCall,?_,?_,?_,?_,by rw [task]; exact quiet,?_⟩
  · intro task lookup
    cases Option.some.inj (hit.symm.trans lookup)
    exact ⟨owner.task,source,rfl⟩
  · rw [entry]
    exact BitVec.toNat_inj.mp (by
      change ((((Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax).setWidth 32).setWidth 64).toNat = _
      rw [Syscall.afterSyscall_rax]
      exact num)
  · rw [entry,show e = Syscall.entryOf (attemptState s i.bits) from rfl,Syscall.entryOf_returnPoint]
    change s.RIP + 2 = _
    rw [pc]; decide
  · rw [entry]
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[4] = _
    rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]
    exact slot
  · rw [entry]
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[3] = _
    rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]
    exact base
  · intro v k
    rw [entry]
    apply (privconst% ProvableZdr.Gate.Contracts.Wire.ReadyProcessor ProvableZdr.Gate.Contracts.Wire.completed_ready)
    · exact (ReadyToStepAt.of_inputs ready).attemptState _
    · exact (VM.processorReady_afterSyscall (VM.ReadyToStepAt.processor ready) i.bits).external _

/-- Identify the child, its syscall, and its saved physical stack from the
fork prefix and the issuing attempt. -/
private theorem ForkHead.pending_reads {h s w tid i mid u es} (span : ForkHead tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (old : ChildTrack rules h s)
    (owner : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4)
    (issued : Attempt.run P s owner i = .syscall mid) (step : Engine.step P s (.run i) = .next u es) :
    FirstDupPending u tid ∧ StatusReads tid s u := by
  obtain ⟨pc,num,ready,setup,code⟩ := span.issue other inv prior old owner gate issued
  obtain ⟨memory,_,_,sp,_,_,quiet⟩ := span.state other inv prior
  have slot : stackPtr s = 0x4479c8 := by rw [sp,pc]; rfl
  exact pending_dup_of_issue owner memory ready setup pc num slot (span.status other inv prior).1
    (quiet owner.task (TaskAt.lookup owner.toTaskAt)) code step

/-- Network delivery changes socket data while preserving the pending child and
its saved return context. -/
theorem FirstDupPending.network {s u : KernelState} {tid id event es} (held : FirstDupPending s tid)
    (step : Engine.step P s (.network id event) = .next u es) : FirstDupPending u tid := by
  obtain ⟨memory,setup,call,pending,num,pc,sp,bx,quiet,ready⟩ := held
  have view := EngineProjection.network_view step
  have cpu := congrArg (fun v : EngineProjection.EngineSocketView => {v.machine with external := u.external}) view
  change u = {s with external := u.external} at cpu
  obtain ⟨tasks,_,_,cur,_,_⟩ := network_child_tables step
  obtain ⟨on,found,phase⟩ := pendingSyscall_lookup call
  have found' : u.external.task? tid = some call.task := by simpa only [KernelData.task?,tasks] using found
  obtain ⟨next,lookup,task,entry⟩ := pendingSyscall?_of (cur.trans on) found' phase
  exact ⟨memory.network step,by rw [cpu]; exact setup.external _,next,lookup,entry ▸ num,entry ▸ pc,entry ▸ sp,entry ▸ bx,task ▸ quiet,
    fun val k => by rw [entry,cpu]; exact ready val k⟩

/-- While the child is pending, the only accepted non-reply decisions are
network events and selections of the current task. -/
private theorem FirstDupPending.nonreply_reads {s u : KernelState} {tid d es} (held : FirstDupPending s tid)
    (mi : MachineInv s) (notReply : ∀ a, d ≠ .reply a) (step : Engine.step P s d = .next u es) :
    FirstDupPending u tid ∧ StatusReads tid s u := by
  obtain ⟨call,_,_⟩ := held.2.2
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  cases d with
  | reply a => exact (notReply a rfl).elim
  | run i => rw [VM.engine_run_pending i current found phase] at step; contradiction
  | resume target a => rw [VM.engine_resume_pending target a current found phase] at step; contradiction
  | schedule picked =>
    by_cases same : picked = tid
    · subst picked
      have same := (Procs.schedule_current_identity current step).1
      exact ⟨same ▸ held,StatusReads.same (congrArg (fun st : KernelState => st.external) same)⟩
    · rw [VM.engine_schedule_other_pending current found phase same] at step; contradiction
  | network => exact ⟨held.network step,fun _ => (PeerView.network step tid).byte _⟩
  | trigger id a => rw [VM.engine_trigger_unarmed id a mi.timers.unarmed] at step; contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => rw [reapExternal_rejected mi.procs.choose_spec.parents mi.pid1.pid1Process] at step; contradiction

/-- Any interval between the first measured dup2 issue and its first reply. -/
inductive FirstDupIssue (tid : Tid) : List Edge → KernelState → Prop where
  | issue {h s u i es mid} : ForkHead tid h s → (ref : KernelData.UserExecution s.external tid) →
      childExecutable s tid ≠ some 4 → Attempt.run P s ref i = .syscall mid →
      FirstDupIssue tid (h ++ [⟨s,.run i,u,es⟩]) u
  | next {h s u d es} : FirstDupIssue tid h s → (∀ a, d ≠ .reply a) →
      FirstDupIssue tid (h ++ [⟨s,d,u,es⟩]) u

theorem FirstDupIssue.status {h s w tid} (span : FirstDupIssue tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) : FirstDupPending s tid ∧ ForkStatusWord h s tid := by
  induction span generalizing w with
  | @issue h s u i es mid head ref gate issued =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    obtain ⟨_,_,_,track,_⟩ := prior (pre := h) (e := e) (tail := []) rfl
    have archive : ForkSources h := fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut])
    obtain ⟨physical,reads⟩ := head.pending_reads other before archive track ref gate issued (last_segment inv.reached).1
    exact ⟨physical,(head.status other before archive).2.step reads⟩
  | @next h s u d es span notReply ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    obtain ⟨physical,word⟩ := ih before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    obtain ⟨pending,reads⟩ := physical.nonreply_reads (prior (pre := h) (e := e) (tail := []) rfl).1 notReply (last_segment inv.reached).1
    exact ⟨pending,word.step reads⟩

theorem FirstDupIssue.pending {h s w tid} (span : FirstDupIssue tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) : FirstDupPending s tid :=
  (span.status other inv prior).1

/-- An accepted dup2 reply resumes this child at the RET. Both possible returns
preserve the copied image and stack, and the recorded sign selects the next stage. -/
theorem FirstDupPending.reply {s u : KernelState} {tid p j answers es} (physical : FirstDupPending s tid)
    (mi : MachineInv s) (held : Holds rules tid p (.setup j) s) (high : 3 ≤ p.statusFd)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ n, Holds rules tid p (.setup n) u ∧ Changes tid (.setup j) ⟨s,.reply answers,u,es⟩ (.setup n) ∧
      DupReturned u tid j n ∧ ForkMemory u tid ∧ ReadyToStepAt 0 true u ∧ VM.SyscallSetup u ∧
      stackPtr u = 0x4479c8 ∧ u.RIP.toNat = 0x400192 ∧
      (∀ t, u.external.task? tid = some t → t.signalPending = false) ∧
      u.regValue .rbx = 0x44e040 ∧ StatusReads tid s u := by
  obtain ⟨memory,setup,call,pending,num,pc,sp,bx,quiet,ready⟩ := physical
  obtain ⟨m,events,n,⟨v,returned,spaces,backing⟩,delivery,next,change,rip,found,_,result,_⟩ :=
    dup_reply_frame mi held high pending num step
  have source := (pendingSyscall_lookup call).2.1
  have refresh := mi.childCalls.refresh mi.procs.choose_spec.tasks source
  have stillQuiet : ({call.task with phase := .user} : Task).signalPending = false := quiet
  rw [VM.deliverSignals_quiet (by simp only [found,Option.all_some,stillQuiet,Bool.not_false])
    (by simp only [found,Option.all_some,refresh,Bool.not_false]) _ none] at delivery
  obtain ⟨state,ev⟩ := Step.Result.next.inj delivery
  subst u; subst es
  have memory' : ForkMemory m tid := memory.of_tables spaces backing (fun t hit => by
    cases Option.some.inj (found.symm.trans hit)
    exact ⟨call.task,source,rfl⟩)
  refine ⟨n,next,change,result,memory',returned ▸ ready v m.external,?_,?_,rip,?_,?_,?_⟩
  · exact returned ▸ setup.install _ _ _ _
  · exact (congrArg stackPtr returned).trans ((Census.syscallComplete_rsp call.entry v).trans sp)
  · intro t hit
    cases Option.some.inj (found.symm.trans hit)
    exact quiet
  · apply (congrArg (fun st : KernelState => st.regValue .rbx) returned).trans
    exact (Vector.getElem_set_ne (by decide) (by decide) (by decide) :
      (call.entry.complete v).get .rbx = call.entry.context.get .rbx).trans bx
  · intro j
    simp only [taskByte,found,source,Option.bind_eq_bind,Option.bind_some,KernelData.space?,spaces,backing]

end ProvableZdr.Gate.Proof.Extra.ChildTrack
