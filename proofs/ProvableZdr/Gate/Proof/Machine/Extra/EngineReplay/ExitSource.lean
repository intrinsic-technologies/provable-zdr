import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Exit
import ProvableZdr.Gate.Proof.Machine.ProcessExitRelease

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection LinuxUser.Syscalls

/-- The remaining reads of the exit stage at the current joint source. Cleanup and
release use their own resources. Notification needs only the committed group status. -/
def ExitReady (j : KernelState) (tid : Tid) (t : Task) (work : Task.ExitWork) (sink : PipeId) : Prop :=
  match work.stage with
  | .cleanup => work.childTidStore = none ∧ t.robustHead = 0 ∧ Syscalls.Exit.mmShared j.external tid t = false
  | .release => ∃ table reader file, ChildReleaseFiles (finishExitStage j.external tid work .notify) t table reader file sink
  | .notify => LastChildThread j.external tid t work.status

/-- Build the pending-step evidence for every selected decision at this joint source.
The last observed sink can predate the physical state on a skipped peer edge. -/
theorem pendingAt {run : ChildRun} {j last : Edge} {t work status}
    (clear : j.before.external.notifyingChild = none) (found : j.before.external.task? run.tid = some t)
    (phase : t.phase = .exiting work) (code : work.status = status)
    (committed : ((j.before.external.process? t.process).bind (·.groupExit)).getD work.status = status)
    (sink : Llama2c.pipeBytes j.before run.sink = Llama2c.pipeBytes last.after run.sink)
    (ready : ExitReady j.before run.tid t work run.sink) : PendingExitStep run last j status := by
  subst status
  refine ⟨sink,.work found phase (fun _ _ => ⟨rfl,by simp [clear],ready⟩),?_⟩
  intro other w row ph
  cases Option.some.inj (found.symm.trans row)
  cases Task.Phase.exiting.inj (phase.symm.trans ph)
  exact ⟨rfl,committed⟩

/-- A solo-paid exit needs no further solo instructions while the joint task is
exiting. The next selected edge sees exactly the current stage and the same sink. -/
theorem paidSource {run past j solo t work last}
    (clear : j.external.notifyingChild = none) (found : j.external.task? run.tid = some t)
    (phase : t.phase = .exiting work)
    (lastSeen : run.steps.getLast? = some last)
    (log : past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId work.status])
    (sink : Llama2c.pipeBytes j run.sink = Llama2c.pipeBytes last.after run.sink)
    (committed : ((j.external.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (ready : ExitReady j run.tid t work run.sink) : NextSource run past j solo := by
  have atWork {other} (row : j.external.task? run.tid = some other) : other.phase = .exiting work :=
    Option.some.inj (found.symm.trans row) ▸ phase
  constructor
  · intro other row live
    simp [Task.exitWork,atWork row] at live
  · intro other row active
    rw [atWork row] at active
    rcases active with nope | ⟨_,nope⟩ | ⟨_,nope⟩ <;> contradiction
  · intro pending
    obtain ⟨row,ph,_⟩ := Contracts.Attempt.ref_task pending
    rw [atWork row] at ph
    contradiction
  · intro other entry row waits
    rw [atWork row] at waits
    rcases waits with ⟨_,eq⟩ | ⟨_,eq⟩ <;> contradiction
  · intro other cause row ph
    rw [atWork row] at ph
    contradiction
  · intro other row user
    rw [atWork row] at user
    rcases user with nope | ⟨_,nope⟩ <;> cases nope
  · intro other w row ph
    cases Task.Phase.exiting.inj ((atWork row).symm.trans ph)
    exact .inr (by simp [log])
  · intro prev status hit paid _ e before _ _
    cases Option.some.inj (lastSeen.symm.trans hit)
    have same : work.status = status := by simpa using log.symm.trans paid
    subst status
    cases before
    exact pendingAt clear found phase rfl committed sink ready
  · intro other row live
    simp [Task.exitWork,atWork row] at live
  · intro other row live
    simp [Task.exitWork,atWork row] at live

/-- Once notification retires the child and publishes the solo event, the two logs
agree and the remaining next-source demands are vacuous, including paid work. -/
theorem retiredSource {run past j solo}
    (gone : j.external.task? run.tid = none)
    (published : past.flatMap Edge.events = run.steps.flatMap Edge.events) : NextSource run past j solo := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  any_goals intro t row; rw [gone] at row; contradiction
  any_goals intro t a row; rw [gone] at row; contradiction
  · intro c
    obtain ⟨row,_⟩ := Contracts.Attempt.ref_task c
    rw [gone] at row
    contradiction
  · intro last status hit paid
    have len := congrArg List.length (published.symm.trans paid)
    simp at len

/-- Once the solo ledger is one exit ahead, each selected joint stage spends the
source witness, with no fresh standalone decision or choice of a different past. -/
private theorem continuePaid {run joint loaded past solo e status}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past e.before solo)
    (paid : past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status])
    (clear : NoChildNotification e) (selected : ChildSink.selected run.tid e = true)
    (actual : Engine.step P e.before e.decision = .next e.after e.events) :
    let updated := {run with steps := run.steps ++ [e]}
    ProjectionPrefix updated joint loaded updated.steps past solo := by
  have unseen : Event.exit run.tid.toProcessId status ∉ run.steps.flatMap Edge.events := by
    cases p.ledger with
    | equal same =>
      have sizes := congrArg List.length (same.trans paid)
      simp at sizes
    | ahead _ _ _ unseen => exact unseen _
  have advanced := advancePaid p source (by simp [paid]) unseen clear selected actual
  exact ⟨advanced.history,advanced.sink,advanced.ledger,advanced.ends⟩

/-- An intermediate cleanup, release or reschedule leaves the solo machine at its
already published exit. The joint successor's actual exit row supplies the next stage. -/
theorem continueSilent {run joint loaded past solo e t work}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past e.before solo)
    (paid : past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId work.status])
    (clear : NoChildNotification e) (selected : ChildSink.selected run.tid e = true)
    (actual : Engine.step P e.before e.decision = .next e.after e.events) (silent : e.events = [])
    (found : e.after.external.task? run.tid = some t) (phase : t.phase = .exiting work)
    (committed : ((e.after.external.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (ready : ExitReady e.after run.tid t work run.sink) :
    let updated := {run with steps := run.steps ++ [e]}
    ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past e.after solo := by
  let updated := {run with steps := run.steps ++ [e]}
  refine ⟨continuePaid p source paid clear selected actual,?_⟩
  apply paidSource (run := updated) clear.2 found phase (by simp [updated]) _ rfl committed ready
  simpa [updated,silent] using paid

/-- Entering or completing cleanup updates only the departing task's phase. -/
private theorem cleanupRow {k tid t work}
    (found : k.task? tid = some t) {next : Task.ExitWork}
    (code : ((k.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (update : next = if work.pfExiting then {work with stage := .release} else
      {work with pfExiting := true}) (id : Tid) :
    (afterCleanup k tid t work).task? id =
      if tid = id then some {t with phase := .exiting next} else k.task? id := by
  subst next
  unfold afterCleanup
  simp only [code]
  change (k.modifyTask tid _).task? id = _
  rw [task?_modifyTask]
  simp only [found,Option.map_some]

private theorem cleanupReady {j : KernelState} {tid t work sink table reader file}
    (found : j.external.task? tid = some t) (phase : t.phase = .exiting work)
    (stage : work.stage = .cleanup) (code : ((j.external.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (store : work.childTidStore = none) (robust : t.robustHead = 0)
    (privateSpace : Syscalls.Exit.mmShared j.external tid t = false)
    (files : ChildReleaseFiles (finishExitStage j.external tid work .notify) t table reader file sink) :
    let next := if work.pfExiting then {work with stage := .release} else {work with pfExiting := true}
    ExitReady {j with external := afterCleanup j.external tid t work} tid {t with phase := .exiting next} next sink := by
  cases flag : work.pfExiting with
  | false =>
    dsimp only [Bool.false_eq_true,ite_false]
    simp only [ExitReady,stage]
    refine ⟨store,robust,List.any_eq_false.mpr ?_⟩
    rintro ⟨id,peer⟩ member tests
    have hit := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tests).1
    have off : tid ≠ id := Ne.symm (by simpa using hit.1)
    have row := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    change (afterCleanup j.external tid t work).task? id = some peer at row
    rw [cleanupRow found code rfl id,ite_eq_right off] at row
    exact List.any_eq_false.mp privateSpace (id,peer) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row) (by simpa using tests)
  | true =>
    have fixed : {work with stage := Task.ExitStage.release, pfExiting := true} =
        {work with stage := Task.ExitStage.release} := by simp [flag]
    simp only [ite_true,fixed,ExitReady]
    let next := afterCleanup j.external tid t work
    let mark := finishExitStage next tid {work with stage := .release} .notify
    let old := finishExitStage j.external tid work .notify
    have tasks : mark.tasks.toList = old.tasks.toList := by
      apply Std.TreeMap.equiv_iff_toList_eq.mp
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro id
      change mark.task? id = old.task? id
      simp only [mark,old,finishExitStage_task,next,cleanupRow found code rfl,flag,ite_true]
      split <;> simp [found]
    have wait := files.wait
    simp only [Task.heldWait,phase,Task.holdsResources,Task.exitWork,Option.any_some,stage] at wait
    refine ⟨table,reader,file,⟨?_,files.found,files.endPoint,?_,?_,?_,files.tableFound,files.separate,files.plain⟩⟩
    · exact ⟨files.noKvm.files,files.noKvm.vms⟩
    · change (mark.tasks.toList.filter _).isEmpty = false
      rw [tasks]; exact files.peer
    · change (mark.tasks.toList.filter _).any _ = false
      rw [tasks]; exact files.privateTable
    · simpa [Task.heldWait,Task.holdsResources,Task.exitWork] using wait

/-- Each cleanup substage advances the same paid replay, given the cleanup's private-memory fact. The subsequent release
reads its table and surviving pipe reader from the original source. -/
theorem continueCleanupShared {run joint loaded past solo j u ans events t work table reader file}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past j solo)
    (paid : past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId work.status])
    (mi : MachineInv j) (current : j.external.current = some run.tid)
    (found : j.external.task? run.tid = some t) (phase : t.phase = .exiting work) (stage : work.stage = .cleanup)
    (code : ((j.external.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (store : work.childTidStore = none) (robust : t.robustHead = 0)
    (shared : Syscalls.Exit.mmShared j.external run.tid t = false)
    (files : ChildReleaseFiles (finishExitStage j.external run.tid work .notify) t table reader file run.sink)
    (actual : Engine.step P j (.reply ans) = .next u events) :
    let updated := {run with steps := run.steps ++ [⟨j,.reply ans,u,events⟩]}
    ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past u solo := by
  have packet := cleanup_packet (p := P) current found phase stage store robust shared ans
  rw [actual] at packet
  split at packet <;> try contradiction
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj packet
  let next := if work.pfExiting then {work with stage := Task.ExitStage.release} else {work with pfExiting := true}
  have status : next.status = work.status := by simp [next]; split <;> rfl
  obtain ⟨_,procs⟩ := mi.procs
  refine continueSilent (work := next) (t := {t with phase := .exiting next}) p source (status ▸ paid) ⟨procs.noNotification,procs.noNotification⟩
    (by simp [ChildSink.selected,current]) actual rfl ?_ rfl ?_ ?_
  · simpa only [ite_true] using cleanupRow (next := next) found code rfl run.tid
  · change ((j.external.process? t.process).bind (·.groupExit)).getD next.status = next.status
    rwa [status]
  · exact cleanupReady found phase stage code store robust shared files

/-- Recover both the process invariant and the unchanged process table from the
accepted release handler, including its stack-growth wrapper. -/
private theorem releaseProcs {j u : KernelState} {tid t work ans events tracked}
    (mi : MachineInv j) (old : Procs.Facts j.external tracked) (current : j.external.current = some tid)
    (found : j.external.task? tid = some t) (phase : t.phase = .exiting work) (stage : work.stage = .release)
    (actual : Engine.step P j (.reply ans) = .next u events) :
    Procs.Facts u.external tracked ∧ u.external.processes = j.external.processes := by
  obtain ⟨ref,lookup,same⟩ := taskAt?_of_task? found
  have pending : j.external.pendingSyscall? tid = none := by
    simp [KernelData.pendingSyscall?,lookup,same,phase,Task.Phase.syscallEntry?]
  cases ran : runOutcome j.external ans (advanceExit work) (Engine.cpuInfo P) with
  | error stop => cases stop <;> simp [Engine.step,current,pending,found,phase,ran,Step.Result.ofStop] at actual
  | ok r =>
    have done_ : Engine.completeSyscall P j tid r = .next u events := by
      simpa [Engine.step,current,pending,found,phase,ran] using actual
    obtain ⟨last,accepted,eq⟩ := Walk.runOutcome_ok ran
    let stable (k : KernelData) := Procs.HandlerState tracked k ∧ OnlyVsockSockets k ∧
      k.current = some tid ∧ k.task? tid = some t ∧ k.processes = j.external.processes
    have kept : r.outcome = .exits ∧ Procs.Facts last.kernel tracked ∧ last.kernel.processes = j.external.processes := by
      apply Walk.retry_exit (P := stable) (Q := fun v k => v = .exits ∧ Procs.Facts k tracked ∧ k.processes = j.external.processes)
        (body := Exit.advance work) _ _ _ accepted
      · intro k id start count perm kind h
        refine ⟨h.1.grow id start count perm kind,?_⟩
        unfold StackGrowth.grow
        split <;> exact h.2
      · intro ctx endState val h raw
        obtain ⟨exits,kept,_,_,groups⟩ := Procs.exit_release_body h.1 h.2.1 h.2.2.1 h.2.2.2.1 phase stage raw
        exact ⟨exits,kept.facts,groups.trans h.2.2.2.2⟩
      · exact ⟨Procs.HandlerState.of_machine mi old,mi.sockets,current,found,rfl⟩
    rw [(completeSyscall_exits kept.1 done_).1,eq]
    exact kept.2

/-- Releasing the private descriptors leaves the child's committed group status
available for notification. All successor facts come from the source and its reply. -/
theorem continueRelease {run joint loaded past solo j u ans events t work table reader file}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past j solo)
    (paid : past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId work.status])
    (mi : MachineInv j) (child : run.tid ≠ pid1) (current : j.external.current = some run.tid)
    (found : j.external.task? run.tid = some t) (phase : t.phase = .exiting work) (stage : work.stage = .release)
    (code : ((j.external.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (files : ChildReleaseFiles (finishExitStage j.external run.tid work .notify) t table reader file run.sink)
    (actual : Engine.step P j (.reply ans) = .next u events) :
    let updated := {run with steps := run.steps ++ [⟨j,.reply ans,u,events⟩]}
    ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past u solo := by
  obtain ⟨_,old⟩ := mi.procs
  obtain ⟨procs,groups⟩ := releaseProcs mi old current found phase stage actual
  obtain ⟨_,silent,_,_,_,workAt⟩ := release_reply_frame current found phase stage files actual
  obtain ⟨next,row,ex⟩ := Option.bind_eq_some_iff.mp workAt
  have notify : next.phase = .exiting {work with stage := .notify} := by
    cases ph : next.phase <;> simp [Task.exitWork,ph] at ex <;> subst_vars <;> rfl
  have group := (procs.leaders _ _ row).trans (old.leaders _ _ found).symm
  have committed : ((u.external.process? next.process).bind (·.groupExit)).getD work.status = work.status := by
    simpa only [KernelData.process?,groups,group] using code
  apply continueSilent (work := {work with stage := .notify}) (t := next) p source paid
    ⟨old.noNotification,procs.noNotification⟩ (by simp [ChildSink.selected,current]) actual silent row notify committed
  exact lastThreadOfProcs procs child row committed

/-- The final accepted notification retires the joint child and settles the event log.
The source kernel determines both the publication and the absence of a successor task. -/
theorem continueNotification {run joint loaded past solo j u ans events t work}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past j solo)
    (paid : past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId work.status])
    (mi : MachineInv j) (child : run.tid ≠ pid1) (current : j.external.current = some run.tid)
    (found : j.external.task? run.tid = some t) (phase : t.phase = .exiting work) (stage : work.stage = .notify)
    (committed : ((j.external.process? t.process).bind (·.groupExit)).getD work.status = work.status)
    (actual : Engine.step P j (.reply ans) = .next u events) :
    let updated := {run with steps := run.steps ++ [⟨j,.reply ans,u,events⟩]}
    ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past u solo := by
  obtain ⟨next,gone,clear,packet⟩ := notificationOnly mi child current found phase stage committed
  have result := packet ans
  rw [actual] at result
  split at result <;> try contradiction
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj result
  let edge := Edge.mk j (.reply ans) u [.exit run.tid.toProcessId work.status]
  let updated := {run with steps := run.steps ++ [edge]}
  have selected : ChildSink.selected run.tid edge = true := by simp [edge,ChildSink.selected,current]
  obtain ⟨_,procs⟩ := mi.procs
  refine ⟨continuePaid (e := edge) p source paid ⟨procs.noNotification,clear⟩ selected actual,?_⟩
  apply retiredSource (run := updated) gone
  simpa [updated,edge] using paid

end ProvableZdr.Gate.Proof.Extra.EngineReplay
