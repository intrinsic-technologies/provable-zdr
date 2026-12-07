import ProvableZdr.Gate.Proof.Sub.PreExec.NormalAt
import ProvableZdr.Gate.Proof.Sub.PreExec.ReporterReply

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath KernelFrame Census CallSetup
open ExecIsolation.ExecReplyPathProof

/-- The transition into the reporter starts with no interrupted syscall at all. -/
theorem normal_entry {h s w d u es tid p j pre f tail}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (step : Engine.step P s d = .next u es) :
    Outside u tid ∨ NormalAt u tid := by
  by_cases out : Outside s tid
  · exact .inl (outside_kept inv src other index step out)
  have noGrowth : ExecNoGrowth := ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  obtain ⟨frame,plain⟩ := (SetupFrame.along_uninterrupted_of_exec inv src other
    (ForkWordSrc.of_row (Kept.configSpill_at_fork Pid1Prov.outputSpill))
    (ForkWordSrc.of_row (Kept.engineWord_at_fork Pid1Prov.outputSpill))
    noGrowth outside_kept cut birth live walk).resolve_left out
  by_cases kernel : SetupFrame.KernelDecision s d
  · rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index out walk.last step kernel noGrowth with away | path
    · exact .inl away
    · refine .inr (fun t e hit phase => ?_)
      obtain ⟨b,was,prior⟩ := path.interrupted _ _ _ hit phase
      exact plain _ _ _ was prior
  · have next := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.nonkernel_uninterrupted) src plain out walk.last step (by
        intro id task found
        have dom := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
          (Option.isSome_of_eq_some found))
        simpa only [index,Option.some.injEq] using dom) kernel
    exact .inr (fun t e => next t e _)

theorem normal_self_run {s u tid i es} (mi : MachineInv s) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) : NormalAt u tid := by
  have no {k : KernelData} (keep : ChildKept s.external k) {t e} (hit : k.task? tid = some t)
      (ph : t.phase = .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK) : False := by
    obtain ⟨b,was,fields⟩ := keep.tasks _ _ hit
    cases Option.some.inj ((TaskAt.lookup owner.toTaskAt).symm.trans was)
    have waiting := fields.2.2.2.1 e (.inr ⟨_,ph⟩)
    rw [Procs.user_of_isUser owner.user] at waiting
    rcases waiting with ⟨_,bad⟩ | ⟨_,bad⟩ <;> cases bad
  intro t e hit ph
  rcases (KernelFrame.run mi step).tasks with kept | ⟨actor,mid,caller,entry,_,kept,_,eq⟩
  · exact no kept hit ph
  · rw [eq,task?_setTask] at hit
    split at hit
    · cases hit; cases ph
    · exact no kept hit ph

theorem normal_parent_run {h s w u tid i es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : tid ≠ pid1) (parent : Control.selected s) (old : NormalAt s tid)
    (step : Engine.step P s (.run i) = .next u es) : NormalAt u tid := by
  have cur : u.external.current = some pid1 := by
    rcases pid1_run_row_or_syscall inv parent step with row | ⟨_,_,_,_,issued⟩
    · exact row.current.trans parent.1
    · obtain ⟨_,_,states,_⟩ := Pid1Prov.measuredSyscall_pending inv parent issued.site step
      exact states ▸ parent.1
  have same := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) mi other parent.1 cur step
  exact fun t e hit => old t e (same ▸ hit)

theorem normal_schedule {s u tid pick es} (cpu : ChildProcessor s tid) (old : NormalAt s tid) (mi : MachineInv s)
    (step : Engine.step P s (.schedule pick) = .next u es) : NormalAt u tid := by
  intro t e hit
  obtain ⟨before,was,_⟩ := (KernelFrame.schedule mi step).tasks.tasks _ _ hit
  exact old.stored (SwitchContext.schedule cpu mi step was).stored t e hit

/-- A reply to the reporter finishes, blocks, or exits. An interrupted phase can
only be installed by a later retry of the blocked syscall. -/
theorem normal_own_reply {s u tid p j ans es r} (mi : MachineInv s) (other : tid ≠ pid1)
    (held : Holds rules tid p (.reporter j) s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (step : Engine.step P s (.reply ans) = .next u es)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NormalAt u tid := by
  have exited (away : u.external.task? tid = none ∨ ∃ t w, u.external.task? tid = some t ∧ t.phase = .exiting w) :
      NormalAt u tid := by
    intro t e hit ph
    rcases away with gone | ⟨b,w,was,ended⟩
    · cases gone.symm.trans hit
    · cases Option.some.inj (was.symm.trans hit)
      cases ended.symm.trans ph
  by_cases group : Engine.syscallNumber call.entry.context = 231
  · exact exited (exitGroup_target mi other pending group step).2
  · have listed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by
      rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
        ProvableZdr.Gate.Proof.Extra.ChildTrack.reporter_number) held call with wr | pause | exit_
      · rw [wr]; decide
      · rw [pause]; decide
      · exact (group exit_).elim
    obtain ⟨handlers,quiet⟩ := Handlers.closed (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
      mi.sockets (KernelFrame.callerTargets mi call) (KernelFrame.ioctlSite mi call) listed ran
    cases out : r.outcome with
    | executes ip sp => exact (quiet.2 ip sp out).elim
    | restores ctx fp => exact (quiet.1 ctx fp out).elim
    | exits => exact exited (exiting_target out done_)
    | blocked =>
      have empty := Std.TreeMap.contains_of_isEmpty (a := tid) (handlers.replied.files.execs mi.childCalls.gate.noExec)
      have shape : ∃ t e w, r.kernel.task? tid = some t ∧ t.phase = .blocked e w ∧
          u = {s with external := {Rseq.scheduleRefreshFor r.kernel tid with current := none}} := by
        simp only [Engine.completeSyscall,out,Rseq.guardTransition,empty,Bool.false_and,Bool.false_eq_true,ite_false] at done_
        split at done_ <;> try contradiction
        split at done_ <;> try contradiction
        split at done_ <;> try contradiction
        cases done_
        exact ⟨_,_,_,by assumption,rfl,rfl⟩
      obtain ⟨t,e,w,row,blocked,rfl⟩ := shape
      intro b en hit ph
      change (Rseq.scheduleRefreshFor r.kernel tid).task? tid = some b at hit
      simp only [Rseq.scheduleRefreshFor,task?_modifyTask,ite_true,row,Option.map_some,Option.some.injEq] at hit
      cases hit
      cases blocked.symm.trans ph
    | returns val =>
      obtain ⟨c,delivery⟩ := returning_delivery out done_
      obtain ⟨_,row,_⟩ := pendingSyscall_lookup c
      let v := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry val)
      have user : v.external.task? tid = some {c.task with phase := .user} := by simp [v,Engine.resumeSyscall,task?_setTask]
      have ready := handlers.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
      have safe : Files.DeliveryReady v.external := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
        ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) ready c _
      have phases := (PhaseFrame.delivery safe (fun t hit => by
        cases Option.some.inj (user.symm.trans hit)
        exact handler_unregistered mi call ran tid c.task row) delivery).1
      intro t e hit ph
      obtain ⟨b,prior,same⟩ := phases tid t hit (by simp [Task.exitWork,ph])
      cases Option.some.inj (user.symm.trans prior)
      cases same.symm.trans ph

end ProvableZdr.Gate.Proof.Sub.PreExec
