import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillStep

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- The exiting leader is the only task in its group. Neither the initial lookup nor the
round-robin fallback in signal delivery can find a recipient. -/
private theorem exitingNoRecipient {k : KernelData} {tid task work} (leaders : Procs.TaskLeaders k)
    (row : k.task? tid = some task) (phase : task.phase = .exiting work) :
    k.wakeForSignal tid.toProcessId tid Signal.SIGKILL = (k, none) := by
  have wanted : k.wantsSignal tid task Signal.SIGKILL = false := by
    simp [KernelData.wantsSignal,Task.exitWork,phase]
  have scan (start) : ((privconst% LinuxUser.Signal.Pending LinuxUser.KernelData.threadsFrom)
      k tid.toProcessId start).find? (fun (id,t) => k.wantsSignal id t Signal.SIGKILL) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨x,t⟩ member
    obtain ⟨found, group⟩ := KfSigkill.threadsFrom_mem member
    have eq : x = tid := congrArg ProcessId.leaderTid ((leaders x t found).symm.trans group)
    subst x
    cases Option.some.inj (row.symm.trans found)
    simp [wanted]
  unfold KernelData.wakeForSignal
  cases present : k.process? tid.toProcessId with
  | none => rfl
  | some g => simp [row,wanted,scan,Id.run]; rfl

/-- The no-recipient branch of `Contracts.Sink.kill_child_effect`. Its committed constructor
forgets the recipient, so retain the empty-recipient test while reducing the handler. -/
private theorem lateKillBody (raw : RawArguments) {ctx after : Context} {out : Outcome} {tid : Tid}
    {sender task : Task} {family : Process} {work : Task.ExitWork}
    (caller : ctx.kernel.currentTask? = some sender) (target : ctx.kernel.task? tid = some task)
    (groupAt : ctx.kernel.signalGroup? tid = some tid.toProcessId)
    (group : ctx.kernel.process? tid.toProcessId = some family) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (other : tid.toProcessId ≠ sender.process) (leaders : Procs.TaskLeaders ctx.kernel)
    (phase : task.phase = .exiting work) (decode : (⟨(raw.arg1.setWidth 32).toNat⟩ : Tid) = tid)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (pos : 0 < (raw.arg1.setWidth 32).toInt) (bound : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    (∃ v, out = .returns v) ∧ (after.kernel = ctx.kernel ∨
      ∃ q, after.kernel = ctx.kernel.modifyProcess tid.toProcessId fun p => {p with sharedPending := q}) := by
  have discard : SendSignal.discardInitStop tid.toProcessId Signal.SIGKILL = pure false := rfl
  have action : SendSignal.action family Signal.SIGKILL = pure {} := rfl
  have queue (user : UserId) : SendSignal.queueEntry sender sender.process family user Signal.SIGKILL Signal.SI_USER =
      pure (.ok (Signal.Info.unqueued Signal.SIGKILL)) := rfl
  have allowed (blocked : Bool) : SendSignal.ignored ctx.kernel tid.toProcessId blocked {} Signal.SIGKILL = pure false := by
    cases blocked <;> simp [SendSignal.ignored, KernelData.unkillable, ordinary] <;> rfl
  have norm : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := fun eq => by
    rw [eq] at pos
    exact (by decide : ¬ 0 < (BitVec.intMin 32).toInt) pos
  have read : getCurrentTask ctx = .ok (sender,ctx) := by
    simp only [getCurrentTask, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.bind, Except.pure, caller]
  have wake := exitingNoRecipient leaders target phase
  simp only [Kill.execute, beq_eq_false_iff_ne.mpr norm, Int.not_le.mpr bound, Int.not_le.mpr pos,
    decide_false, Bool.or_self, Bool.false_eq_true, ite_false, sig] at ran
  simp only [StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    pure, Except.pure, Except.bind, read, decode, groupAt, group,
    show ¬ Signal.NSIG < Signal.SIGKILL by decide, ite_false] at ran
  have receiver : (((ctx.kernel.task? tid).map fun t => (⟨t.credentials,t.blockedSignals⟩ : ExitedLeader))
      <|> family.exitedLeader) = some ⟨task.credentials,task.blockedSignals⟩ := by rw [target]; rfl
  rw [receiver] at ran
  simp only [discard,action,queue,beq_eq_false_iff_ne.mpr other,pure,Bool.false_eq_true,ite_false] at ran
  simp only [wake,modifyKernel,setKernel,get,getThe,MonadStateOf.get,modify,modifyGet,
    MonadStateOf.modifyGet,bind,Option.isSome_none] at ran
  repeat' split at ran
  all_goals
    try simp only [allowed,Bool.false_eq_true,ite_false,bind,StateT.bind,StateT.modifyGet,
      pure,StateT.pure,Except.pure,Except.bind] at ran
    repeat' split at ran
  all_goals first | contradiction | (cases ran; exact ⟨⟨_,rfl⟩,.inl rfl⟩) |
    (cases ran; exact ⟨⟨_,rfl⟩,.inr ⟨_,rfl⟩⟩)

/-- A late kill can enqueue a signal but the child's existing exit code survives. -/
theorem lateParentKillGroup {h s w answers u es c i q tid old work} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (nr : c.nr = 62) (active : (monAt installed h).active = some i)
    (attempt : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid)
    (oldAt : s.external.task? tid = some old) (exiting : old.phase = .exiting work) :
    (u.external.process? tid.toProcessId).bind Process.groupExit =
      (s.external.process? tid.toProcessId).bind Process.groupExit := by
  have scanned := Contracts.Attempt.call_reply rfl call
  rw [parent] at scanned
  obtain ⟨ref,_,num,args,_⟩ := scanned
  obtain ⟨present,ph,current⟩ := Contracts.Attempt.ref_task ref
  obtain ⟨⟨_,_,_,chosen,record,_,childAt,lo,hi,arg,resolved,family,group,_⟩,sig⟩ :=
    inv.endpoint.refined.kill.pending ref.task ref.entry present (.inl ph) (num.symm.trans nr)
  cases Option.some.inj (active.symm.trans chosen)
  cases Option.some.inj (attempt.symm.trans record)
  cases Option.some.inj (child.symm.trans childAt)
  let raw := Engine.syscallArguments ref.entry.context
  have decode : (⟨(raw.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [raw,arg] using Contracts.Attempt.setWidth_tid hi
  have value := congrArg Tid.val decode
  change (raw.arg1.setWidth 32).toNat = tid.val at value
  have signed := BitVec.toInt_eq_toNat_of_lt (x := raw.arg1.setWidth 32) (by
    change 2 * (raw.arg1.setWidth 32).toNat < 2^32
    change tid.val < 2^22 at hi
    omega)
  have separate : tid.toProcessId ≠ .namespaceInit := fun eq => by
    have v := congrArg ProcessId.val eq
    change tid.val = 1 at v
    omega
  obtain ⟨pt,ptAt,owner,_⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (present.symm.trans ptAt)
  have caller : s.external.currentTask? = some ref.task := by
    change s.external.current.bind s.external.task? = some ref.task
    rw [show s.external.current = some pid1 from current]
    exact present
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨r,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call parent
  rw [nr,args] at dispatch
  obtain ⟨last,body,_,_,sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release (body := Kill.execute) rfl dispatch
  obtain ⟨⟨v,out⟩,kernel⟩ := lateKillBody raw caller oldAt resolved group separate (owner ▸ separate)
    facts.leaders exiting decode
    (by change ((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [signed,value]; omega) (by rw [signed,value]; exact_mod_cast hi) body
  have unchanged : VM.NoKvm last.kernel ∧ last.kernel.task? pid1 = some ref.task ∧
      (last.kernel.process? tid.toProcessId).bind Process.groupExit =
        (s.external.process? tid.toProcessId).bind Process.groupExit := by
    rcases kernel with same | ⟨q,changed⟩
    · rw [same]; exact ⟨src.machine.pid1.noKvm,present,rfl⟩
    · rw [changed]
      refine ⟨⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩,present,?_⟩
      rw [Procs.process?_modifyProcess,ite_eq_left rfl,group]
      rfl
  obtain ⟨noKvm,root,same⟩ := unchanged
  have exactKernel := sweep noKvm
  rw [← exactKernel] at root same
  have quiet (t) (found : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseqNotify = false := by
    cases Option.some.inj (root.symm.trans found)
    exact ⟨inv.endpoint.pid1Quiet.not_pending present,src.machine.childCalls.refresh facts.tasks present⟩
  obtain ⟨pending,after⟩ := Contracts.Attempt.complete_returns out quiet complete
  rw [after]
  exact same

/-- Only a fact about earlier history remains. The pending kill restricts this obligation to
the actual site at which the proof needs the current task's and group's exit codes. -/
def ParentKillSourceStatus : Prop :=
  ∀ {h s w i q run joint last status t work}, Invariant installed h s w → SourceFacts h s →
    ∀ ref : KernelData.PendingSyscall s.external pid1, (Engine.syscallNumber ref.entry.context).toNat = 62 →
    Recorded h i q run joint → Current h i q run.tid →
    run.steps.getLast? = some last → PendingWork run.tid last.after status →
    s.external.task? run.tid = some t → t.phase = .exiting work →
    work.status = status ∧ ((s.external.process? t.process).bind Process.groupExit).getD work.status = status

theorem parentKillExitStatusOf (prior : ParentKillSourceStatus) : ParentKillExitStatus := by
  intro h s w answers u es c i q run joint last code t work inv src step call parent nr rec cur atLast pending found ph
  have scanned := Contracts.Attempt.call_reply rfl call
  rw [parent] at scanned
  obtain ⟨ref,_,num,_,_⟩ := scanned
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have other : run.tid ≠ pid1 := fun eq => by rw [eq] at lo; exact Nat.lt_irrefl 1 lo
  have phases := ((parentKillFrame inv src step call parent nr).phases run.tid other).symm
  rw [found,Option.map_some,ph] at phases
  obtain ⟨old,oldAt,oldPhase⟩ := Option.map_eq_some_iff.mp phases
  obtain ⟨oldCode,oldGroup⟩ := prior inv src ref (num.symm.trans nr) rec cur atLast pending oldAt oldPhase
  have keep := lateParentKillGroup inv src step call parent nr cur.1 rec.attempt rec.channels.1 oldAt oldPhase
  obtain ⟨_,beforeFacts⟩ := src.machine.procs
  obtain ⟨_,afterFacts⟩ := Fields.Procs.step_reply inv src.machine step
  rw [beforeFacts.leaders _ _ oldAt] at oldGroup
  rw [afterFacts.leaders _ _ found,keep]
  exact ⟨oldCode,oldGroup⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
