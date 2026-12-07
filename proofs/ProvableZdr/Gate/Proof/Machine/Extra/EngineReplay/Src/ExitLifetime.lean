import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitingDescriptorFrame
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineNoWait

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
/-- Resources carried from the last live engine state through its cleanup and release rows. -/
structure ExitResources (s : KernelState) (tid : Tid) (source : PipeId) (work : Task.ExitWork) : Prop where
  image : EngineAt s tid
  stdin : ∃ f, descriptorFile? s tid 0 = some f ∧ f.target = .pipe source
  wait : work.wait = none

theorem ExitResources.ofFrame {s u tid pipe t t' work next}
    (frame : ExitingDescriptorFrame s u tid) (old : ExitResources s tid pipe work)
    (before : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (after : u.external.task? tid = some t') (last : t'.phase = .exiting next) :
    ExitResources u tid pipe next := by
  obtain ⟨f,slot,target⟩ := old.stdin
  have same := frame.work
  simp only [before,after,Option.bind_some,Task.exitWork,phase,last,Option.some.injEq] at same
  exact ⟨⟨old.image.1,frame.image.trans old.image.2⟩,⟨f,frame.stdin f pipe slot target,target⟩,same ▸ old.wait⟩

private theorem releaseNotEarly {h s tid t work answers r u es t' next}
    (src : SourceFacts h s) (sel : s.external.current = some tid) (row : s.external.task? tid = some t)
    (released : work.stage = .release)
    (raw : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (after : u.external.task? tid = some t') (ph : t'.phase = .exiting next) : next.stage = .notify := by
  obtain ⟨v,ev,drop,action⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseStep ProvableZdr.Gate.Proof.Extra.KernelStop.release_outcome)
    (answers := answers) src.extra.stop src.machine sel row released
  simp only [Syscalls.runOutcome,action] at raw
  cases answers <;> cases raw
  have ext := KernelFrame.completed_exit rfl done_
  let base := VM.finishExitStage s.external tid work .notify
  have ready : KernelStop.ReleaseTables base :=
    ⟨src.extra.stop.files,src.extra.stop.ownership.1,src.extra.stop.ownership.2,src.machine.sockets,⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩⟩
  have drop' : base.releaseDepartedE [t] = .ok (v,ev) := drop
  have tasks := (KernelStop.release_departed_files ready drop').tasks
  have same : base.task? tid = some t' := by
    rw [ext] at after
    change v.task? tid = some t' at after
    simpa only [KernelData.task?,tasks] using after
  simp only [base,VM.finishExitStage_task,ite_true,row,Option.map_some,Option.some.injEq] at same
  subst t'
  exact congrArg Task.ExitWork.stage (Task.Phase.exiting.inj ph).symm

private theorem notifyGone {s tid t work answers r u es}
    (mi : MachineInv s) (sel : s.external.current = some tid) (found : s.external.task? tid = some t)
    (ph : t.phase = .exiting work) (stage : work.stage = .notify)
    (raw : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : u.external.task? tid = none := by
  obtain ⟨out,_,st,reported,_,retired,shape⟩ := KernelFrame.exit_notify_result mi sel found ph stage raw
  rw [KernelFrame.completed_exit out done_]
  have gone := retired.task tid
  simp only [ite_true] at gone
  rcases shape with same | reaped
  · rw [same]; exact gone
  · rw [reaped]
    simp only [KernelData.task?,KernelData.reapProcess,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
    change (Option.map _ ((VM.retireExitTask _ tid t.process).tasks[tid]?)) = none
    rw [show (VM.retireExitTask _ tid t.process).tasks[tid]? = none from gone]; rfl

private theorem exitingStepCases {h w} {e : Edge} {tid pipe t t' work next}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (found : e.before.external.task? tid = some t) (ph : t.phase = .exiting work)
    (other : tid ≠ pid1) (old : work.stage ≠ .notify → ExitResources e.before tid pipe work)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (after : e.after.external.task? tid = some t') (phase : t'.phase = .exiting next)
    (early : next.stage ≠ .notify) : work.stage ≠ .notify ∧ ExitResources e.after tid pipe next := by
  have framed (frame : ExitingDescriptorFrame e.before e.after tid) : work.stage ≠ .notify ∧ ExitResources e.after tid pipe next := by
    have same := frame.work
    simp only [found,after,Option.bind_some,Task.exitWork,ph,phase,Option.some.injEq] at same
    exact ⟨same ▸ early,(old (same ▸ early)).ofFrame frame found ph after phase⟩
  by_cases own : e.actor = some tid
  · obtain ⟨s,d,u,es⟩ := e
    cases d with
    | schedule who =>
      cases Option.some.inj own
      by_cases sel : s.external.current = some tid
      · obtain ⟨eq,_⟩ := Procs.schedule_current_identity (u := u) sel step
        subst u
        exact framed (ExitingDescriptorFrame.ofTables rfl rfl rfl rfl)
      · exact framed (ExitingDescriptorFrame.scheduleBack inv src sel found ph step)
    | resume who a =>
      cases Option.some.inj own
      obtain ⟨_,_,task,entry,wait,_,_,hit,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
      cases Option.some.inj (found.symm.trans hit)
      cases ph.symm.trans blocked
    | run inputs =>
      have sel : s.external.current = some tid := own
      cases ex : s.external.userExecution? tid with
      | none => simp [Engine.step,sel,ex] at step
      | some ref =>
        have row : s.external.task? tid = some ref.task := (Option.some_get ref.present).symm
        cases Option.some.inj (found.symm.trans row)
        cases ph.symm.trans (Procs.user_of_isUser ref.user)
    | reply answers =>
      have sel : s.external.current = some tid := own
      cases KernelFrame.reply src.machine step with
      | syscall call r pending ran done_ =>
        cases Option.some.inj (call.selected.symm.trans sel)
        obtain ⟨_,hit,active⟩ := pendingSyscall_lookup call
        cases Option.some.inj (found.symm.trans hit)
        cases ph.symm.trans active
      | exit r cur hit was raw done_ =>
        cases Option.some.inj (cur.symm.trans sel)
        cases Option.some.inj (found.symm.trans hit)
        cases Task.Phase.exiting.inj (ph.symm.trans was)
        cases stage : work.stage with
        | notify => cases (notifyGone src.machine cur found ph stage raw done_).symm.trans after
        | release => exact (early (releaseNotEarly src cur found stage raw done_ after phase)).elim
        | cleanup =>
          obtain ⟨slot,image,_,_,row,last,wait⟩ := cleanupKeepsExitResources inv src cur found ph stage raw done_
          cases Option.some.inj (after.symm.trans row)
          cases Task.Phase.exiting.inj (phase.symm.trans last)
          have old := old (by rw [stage]; decide)
          obtain ⟨f,fd,target⟩ := old.stdin
          exact ⟨by decide,⟨old.image.1,image.trans old.image.2⟩,⟨f,slot.trans fd,target⟩,wait.trans old.wait⟩
      | start cur hit was =>
        cases Option.some.inj (cur.symm.trans sel)
        cases Option.some.inj (found.symm.trans hit)
        cases ph.symm.trans was
    | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => contradiction
  · exact framed (ExitingDescriptorFrame.peerStep inv src other found ph own step)

theorem ExitResources.step {h w} {e : Edge} {tid pipe t t' work next}
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (found : e.before.external.task? tid = some t) (ph : t.phase = .exiting work)
    (old : ExitResources e.before tid pipe work)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (after : e.after.external.task? tid = some t') (phase : t'.phase = .exiting next)
    (early : next.stage ≠ .notify) : ExitResources e.after tid pipe next :=
  (exitingStepCases inv src found ph old.image.1 (fun _ => old) step after phase early).2

/-- Follow an actual interval of exiting rows, with the source archive available at
each edge. The final release row still owns the resources needed for release. -/
theorem ExitResources.interval {h start finish tid pipe t work} {edges : List Edge}
    (archive : ∀ {pre e tail}, edges = pre ++ e :: tail →
      (∃ w, Invariant installed (h ++ pre) e.before w) ∧ SourceFacts (h ++ pre) e.before)
    (path : AdmittedEdges start edges finish)
    (rows : ∀ e ∈ edges, ∃ t' next, e.after.external.task? tid = some t' ∧
      t'.phase = .exiting next ∧ next.stage ≠ .notify)
    (found : start.external.task? tid = some t) (phase : t.phase = .exiting work)
    (seed : ExitResources start tid pipe work) :
    ∃ t' next, finish.external.task? tid = some t' ∧ t'.phase = .exiting next ∧ ExitResources finish tid pipe next := by
  induction edges generalizing h start t work with
  | nil => cases path; exact ⟨_,_,found,phase,seed⟩
  | cons e tail ih =>
    obtain ⟨rfl,step,rest⟩ := path
    obtain ⟨⟨w,inv⟩,src⟩ := archive (pre := []) rfl
    obtain ⟨t',next,row,ph,early⟩ := rows e List.mem_cons_self
    have nextSeed := ExitResources.step inv src found phase seed step row ph early
    apply ih (h := h ++ [e]) _ rest (fun x mem => rows x (List.mem_cons_of_mem e mem)) row ph nextSeed
    intro pre x post cut
    simpa only [List.append_assoc,List.singleton_append] using
      archive (pre := e :: pre) (e := x) (tail := post) (congrArg (e :: ·) cut)

def EarlyExitRow (s : KernelState) (tid : Tid) : Prop :=
  ∃ t work, s.external.task? tid = some t ∧ t.phase = .exiting work ∧ work.stage ≠ .notify

/-- The contiguous cleanup/release suffix starts on a specific accepted edge.
Taking the last ingress prevents an older incarnation of the same TID from seeding the walk. -/
theorem earlyExitCut {h finish tid} (reach : Reached installed h finish)
    (other : tid ≠ pid1) (early : EarlyExitRow finish tid) :
    ∃ front e tail, h = front ++ e :: tail ∧ ¬ EarlyExitRow e.before tid ∧
      EarlyExitRow e.after tid ∧ Engine.step P e.before e.decision = .next e.after e.events ∧
      AdmittedEdges e.after tail finish ∧ ∀ x ∈ tail, EarlyExitRow x.after tid := by
  induction reach with
  | @boot b s ok loaded =>
    obtain ⟨t,_,row,_⟩ := early
    exact ((ProcessDomain.boot loaded).task tid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).elim
      (fun same => (other same).elim) (fun bad => by cases bad)
  | @snoc hist before d after es prior step ih =>
    let last : Edge := ⟨before,d,after,es⟩
    by_cases old : EarlyExitRow before tid
    · obtain ⟨front,e,tail,cut,fresh,start,first,path,kept⟩ := ih old
      refine ⟨front,e,tail ++ [last],by simp [cut,last],fresh,start,first,?_,?_⟩
      · exact (privconst% ProvableZdr.Gate.Proof.Machine.EngineImageHistory ProvableZdr.Gate.Proof.ChildFds.append_step)
          path (e := last) rfl step
      · intro x mem
        rcases List.mem_append.mp mem with prior | recent
        · exact kept x prior
        · cases List.mem_singleton.mp recent; exact early
    · exact ⟨hist,last,[],rfl,old,early,step,rfl,by simp⟩

theorem exitResourcesAtOfStart {h j w tid pipe}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (other : tid ≠ pid1)
    (early : EarlyExitRow j tid)
    (seed : ∀ {front e tail}, h = front ++ e :: tail → ¬ EarlyExitRow e.before tid →
      Engine.step P e.before e.decision = .next e.after e.events →
      (∀ x ∈ tail, EarlyExitRow x.after tid) →
      ∀ t work, e.after.external.task? tid = some t → t.phase = .exiting work →
      work.stage ≠ .notify → ExitResources e.after tid pipe work) :
    ∀ t work, j.external.task? tid = some t → t.phase = .exiting work → ExitResources j tid pipe work := by
  obtain ⟨front,e,tail,cut,fresh,⟨t,work,hit,ph,stage⟩,first,path,kept⟩ := earlyExitCut inv.reached other early
  have initial := seed cut fresh first kept t work hit ph stage
  have archive {pre : List Edge} {x : Edge} {post : List Edge} (eq : tail = pre ++ x :: post) :
      (∃ v, Invariant installed ((front ++ [e]) ++ pre) x.before v) ∧ SourceFacts ((front ++ [e]) ++ pre) x.before := by
    have split : h = ((front ++ [e]) ++ pre) ++ x :: post := by simp [cut,eq]
    obtain ⟨v,prior⟩ := inv.prefix ((front ++ [e]) ++ pre).length x (by simp [split])
    exact ⟨⟨v,by simpa only [split,List.take_left] using prior⟩,Sub.Pid1FdSources.src_at src split⟩
  obtain ⟨t',next,row,last,resources⟩ := ExitResources.interval archive path kept hit ph initial
  intro actual wk atEnd endPhase
  cases Option.some.inj (row.symm.trans atEnd)
  cases Task.Phase.exiting.inj (last.symm.trans endPhase)
  exact resources

/-- The first cleanup or release row of this recorded engine incarnation. -/
def RecordedExitIngress : Prop :=
  ∀ {h j w i q run joint front} {e : Edge} {tail : List Edge}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid → h = front ++ e :: tail →
    ¬ EarlyExitRow e.before run.tid → Engine.step P e.before e.decision = .next e.after e.events →
    (∀ x ∈ tail, EarlyExitRow x.after run.tid) →
    ∀ t work, e.after.external.task? run.tid = some t → t.phase = .exiting work →
    work.stage ≠ .notify → ExitResources e.after run.tid run.source work

theorem exitSourcesOfIngress (ingress : RecordedExitIngress) : ExitStdinSource ∧ ExitWaitSource := by
  have carry {h j w i q run joint t work} (inv : Invariant installed h j w) (src : SourceFacts h j)
      (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
      (found : j.external.task? run.tid = some t) (ph : t.phase = .exiting work) (early : work.stage ≠ .notify) :
      ExitResources j run.tid run.source work := by
    have bounds := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have other : run.tid ≠ pid1 := fun eq => by rw [eq] at bounds; exact Nat.lt_irrefl 1 bounds
    exact exitResourcesAtOfStart inv src other ⟨t,work,found,ph,early⟩
      (fun cut => ingress inv src rec cur cut) t work found ph
  constructor
  · intro h j w i q run joint t work inv src rec cur found ph stage
    have saved := carry inv src rec cur found ph stage
    obtain ⟨f,slot,pipe⟩ := saved.stdin
    have apart := (recordExecStdin inv src rec).2
    exact ⟨saved.image,f,slot,fun eq => apart (OpenTarget.pipe.inj (pipe.symm.trans eq))⟩
  · intro h j w i q run joint t work inv src rec cur found ph stage
    exact (carry inv src rec cur found ph stage).wait

theorem engineReleaseFilesOfIngress (ingress : RecordedExitIngress) : EngineReleaseFilesSrc :=
  let sources := exitSourcesOfIngress ingress
  engineReleaseFilesOfSources sources.1 sources.2

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
