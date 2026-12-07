import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitWorkParent
import ProvableZdr.Gate.Proof.Machine.ProcessWait
import ProvableZdr.Gate.Proof.Files.CloseHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Parent wait4 cannot replace the row of an exiting child. Even a successful reap
only changes tasks that were blocked waiting for the reaped PID. -/
private theorem waitChildRow {k : KernelData} {tid t work raw answers cpu r}
    (current : k.current = some pid1) (other : tid ≠ pid1)
    (row : k.task? tid = some t) (phase : t.phase = .exiting work)
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r) : r.kernel.task? tid = some t := by
  let S := fun (k : KernelData) => k.current = some pid1 ∧ k.task? tid = some t
  let Q := fun (_ : Outcome) (k : KernelData) => k.task? tid = some t
  have scan (target addr usage nohang) : Execs.Outcomes S Q
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
    rintro ctx last out ⟨cur,atT⟩ op
    change last.kernel.task? tid = some t
    cases Procs.WaitCall.scan op with
    | unchanged v same => exact same ▸ atT
    | parked blockRun =>
      obtain ⟨_,id,_,_,active,_,_,change⟩ := Contracts.Attempt.block_run_frame blockRun
      cases Option.some.inj (active.symm.trans cur)
      rwa [change,task?_setTask,ite_eq_right (Ne.symm other)]
    | reaped v caller id g account _ _ _ _ memory =>
      have kept := (Contracts.Attempt.reap_frame ctx.kernel id caller.process
        (fun p => {p with reapedUsage := p.reapedUsage.add account})).2.2.2 tid t atT
        (by intro en w bad; rw [phase] at bad; cases bad)
      have tables {a b : KernelData} (frame : Procs.MemoryFrame a b) : b.tasks = a.tasks := by cases frame; rfl
      simpa only [KernelData.task?,tables memory] using kept
  have body : Execs.Outcomes S Q (Wait4.execute raw) := by
    unfold Wait4.execute
    repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
      | with_reducible exact scan ..
      | with_reducible apply Execs.Outcomes.ret (fun _ h => h.2)
      | with_reducible apply Execs.Outcomes.stop_bind
      | with_reducible apply Execs.Outcomes.stop
      | split
  obtain ⟨last,execute,_,tasks⟩ := Cleanup.OpenEvents.dispatch_outcome_frame
    (body := fun raw => growingStacks (Wait4.execute raw)) rfl ran
  have remains := KernelFrame.stack_retries (Q := Q) (ctx := ⟨k,answers,[],none,cpu⟩) (by
    intro ctx after value grew op
    exact body ⟨grew.quiet.current.trans current, (show ctx.kernel.task? tid = k.task? tid by
      simp only [KernelData.task?,grew.quiet.tasks]).trans row⟩ op) execute
  simpa only [Q,KernelData.task?,tasks] using remains

private theorem completeCode {s u : KernelState} {h w answers r es tid}
    (inv : Invariant installed h s w) (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    workCode tid u = (r.kernel.task? tid).bind (fun t => t.exitWork.map Task.ExitWork.status) := by
  obtain ⟨⟨_,_,noRestore⟩,noExec⟩ := KernelFrame.handlerKept mi pending ran
  have views (eq : (u.external.task? tid).map taskSignalView = (r.kernel.task? tid).map taskSignalView) :
      workCode tid u = (r.kernel.task? tid).bind (fun t => t.exitWork.map Task.ExitWork.status) := by
    have same := congrArg (fun obs => obs.bind fun v => v.2.1.map Task.ExitWork.status) eq
    simpa only [workCode,Option.bind_map,Function.comp_def,taskSignalView] using same
  cases out : r.outcome with
  | exits => rw [workCode,(completeSyscall_exits out done_).1]
  | blocked => exact views ((completeSyscall_blocked_signalView out done_).2 tid)
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | executes ip stack => exact (noExec rfl ip stack out).elim
  | returns value =>
    have calm := (Fields.Pid1.replyHandler inv mi call pending ran).1.quiet
    have quiet : (r.kernel.task? pid1).all (fun t => !t.signalPending) := by
      cases found : r.kernel.task? pid1 with
      | none => rfl
      | some t => simp [calm.not_pending found]
    exact views (completeSyscall_return_signalView out quiet done_ tid)

/-- The syscall sites between the parent's fork return and the child's wait. -/
def ParentPendingCalls : Prop :=
  ∀ {h s w tid t}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    s.external.task? tid = some t → ∀ call : KernelData.PendingSyscall s.external pid1,
      (Engine.syscallNumber call.entry.context).toNat ∈ [3,62,230,61]

theorem parentReplyKeepsPendingOf (sites : ParentPendingCalls) : ParentReplyKeepsPending := by
  intro h s w tid status answers u es inv src other selected old step
  obtain ⟨t,row,obs⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨work,workAt,code⟩ := Option.map_eq_some_iff.mp obs
  have phase : t.phase = .exiting work := by
    cases ph : t.phase <;> simp [Task.exitWork,ph] at workAt
    cases workAt; rfl
  have mi := src.machine
  rcases reply_cases mi.seccomp step with ⟨idle,_⟩ | ⟨owner,current,cases⟩
  · cases selected.symm.trans idle
  cases Option.some.inj (current.symm.trans selected)
  rcases cases with ⟨call,r,pending,ran,done_⟩ | ⟨task,_,_,found,ph,_⟩ |
      ⟨task,_,found,ph,_⟩ | ⟨task,_,_,_,found,ph,_⟩
  case inr.inl | inr.inr.inl | inr.inr.inr =>
    have good := (mi.pid1.settled task found).phase
    rw [ph] at good; exact good.elim
  have choices := sites inv src other row call
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  have finish := completeCode (tid := tid) inv mi call pending ran done_
  have exactRow (eq : r.kernel.task? tid = some t) : PendingWork tid u status := by
    change workCode tid u = some status
    rw [finish,eq]; simp [workAt,code]
  rcases choices with close | kill | sleep | wait
  · have tables := (Files.close_dispatch_tables mi.sockets
      (show Syscalls.execute s.external 3 _ answers _ = .ok r from (show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq close) ▸ ran)).2.1
    exact exactRow (by simpa only [KernelData.task?,tables] using row)
  · have hit : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 62 := by
      simp [Edge.call,selected,pending,kill]
    obtain ⟨c,seen,who,nr⟩ := hit
    exact (parentKillWorkCode inv src step seen who nr other).trans old
  · have frame := SetterFrame.SleepCall.dispatch
      (show Syscalls.execute s.external 230 _ answers _ = .ok r from (show Engine.syscallNumber call.entry.context = 230 from BitVec.eq_of_toNat_eq sleep) ▸ ran)
    have same := congrArg (fun opt => opt.bind fun work => work.map Task.ExitWork.status) (frame.weak.work tid)
    change workCode tid u = some status
    rw [finish]
    exact (by simpa only [Option.bind_map,Function.comp_def,workCode] using same :
      (r.kernel.task? tid).bind (fun t => t.exitWork.map Task.ExitWork.status) = workCode tid s).trans old
  · apply exactRow
    exact waitChildRow selected other row phase ((show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq wait) ▸ ran)

/-- The exiting task still carries the status stored on the last selected edge. -/
theorem savedExitStatus (waits : Pid1ChildWaits) (sites : ParentPendingCalls)
    {h s w i q run joint last status t work} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (seen : run.steps.getLast? = some last) (pending : PendingWork run.tid last.after status)
    (found : s.external.task? run.tid = some t) (phase : t.phase = .exiting work) :
    work.status = status := by
  have kept := currentPendingWork waits (parentReplyKeepsPendingOf sites) inv src rec cur seen pending
  simpa only [PendingWork,found,Option.bind_some,Task.exitWork,phase,Option.map_some,Option.some.injEq] using kept

/-- The current group status used when the kernel publishes the exiting task's status. -/
def ParentKillGroupStatus : Prop :=
  ∀ {h s w i q run joint t work}, Invariant installed h s w → SourceFacts h s →
    ∀ ref : KernelData.PendingSyscall s.external pid1, (Engine.syscallNumber ref.entry.context).toNat = 62 →
    Recorded h i q run joint → Current h i q run.tid →
    s.external.task? run.tid = some t → t.phase = .exiting work →
    ((s.external.process? t.process).bind Process.groupExit).getD work.status = work.status

theorem parentKillSourceStatusOf (waits : Pid1ChildWaits) (sites : ParentPendingCalls)
    (group : ParentKillGroupStatus) : ParentKillSourceStatus := by
  intro h s w i q run joint last status t work inv src ref number rec cur seen pending found phase
  have code := savedExitStatus waits sites inv src rec cur seen pending found phase
  exact ⟨code,(group inv src ref number rec cur found phase).trans code⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
