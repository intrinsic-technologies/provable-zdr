import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkDomain
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExec
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Contracts.Socket.Reply

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- A runnable inode-4 child is in its recorded engine phase. Either gate
row would require a pipe in fd 5, which the engine descriptor table excludes. -/
theorem record_engine_of_resume {h s w tid r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) (image : childExecutable s tid = some 4)
    (resume : taskResume? s tid = some r) : RecordedPhase h s tid .engine := by
  obtain ⟨task,found⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
    ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) resume
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ := incarnation old inv.endpoint.refined.lifetime.domain other found
  have impossible {j} (row : SetupRow s tid p j) : False := by
    obtain ⟨_,_,_,_,file,_⟩ := row r resume
    rcases mi.childFds.engine _ 5 _ other image file with «ends» | ⟨_,target,_⟩
    · simp [ChildStdio] at «ends»
    · rcases target with bad | bad <;> cases bad
  cases ph with
  | setup j => exact (impossible walk.last.2).elim
  | reporter j => exact (impossible walk.last.2.1).elim
  | engine => exact ⟨pre,f,tail,p,cut,birth,live,walk⟩
  | retired => cases walk.last.2.symm.trans found
  | engineExit | killed | loaderDeath | reporterExit => cases walk.last.2.symm.trans resume

/-- The recorded engine retains its phase or advances to its actual exit
or disappearance. Every surviving non-exiting task still has inode 4. -/
theorem RecordedPhase.engine_step {h e tid} (record : RecordedPhase h e.before tid .engine)
    (index : outstandingChild (h ++ [e]) = some tid) (outside : Outside e.after tid)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    RecordedPhase (h ++ [e]) e.after tid (afterExec e.after tid) := by
  cases found : e.after.external.task? tid with
  | none =>
    simp only [afterExec,found]
    exact record.advance index step found (fun _ _ => retired_of_absent found)
  | some task =>
    by_cases exiting : ∃ work, task.phase = .exiting work
    · obtain ⟨work,phase⟩ := exiting
      simp only [afterExec,found,phase]
      apply record.advance (b := .engineExit) index step trivial
      intro p _
      refine ⟨⟨⟨task,work,found,phase⟩,?_⟩,?_⟩
      · intro _ t entry wait ht blocked
        cases Option.some.inj (found.symm.trans ht)
        cases phase.symm.trans blocked
      · simp [taskResume?,found,phase]
    · have image := (outside task found).resolve_right exiting
      have classify : afterExec e.after tid = .engine := by
        cases phase : task.phase <;> first | solve | simp only [afterExec,found,phase] | exact (exiting ⟨_,phase⟩).elim
      rw [classify]
      exact record.advance index step rfl (fun _ _ => ⟨⟨image,fun gate => (gate image).elim⟩,image⟩)

/-- Both forms of a completed instruction attempt preserve a surviving
child's executable mapping. A syscall issue additionally replaces its phase. -/
private theorem outside_run {s u : KernelState} {tid i es} (mi : MachineInv s)
    (image : childExecutable s tid = some 4) (step : Engine.step P s (.run i) = .next u es) : Outside u tid := by
  intro t found
  left
  rcases (KernelFrame.run mi step).tasks with kept | ⟨id,mid,caller,entry,who,kept,was,endAt⟩
  · obtain ⟨before,prior,fields⟩ := kept.tasks tid t found
    exact (childExecutable_of_task kept.exe found prior fields.1).trans image
  · by_cases actor : id = tid
    · subst id
      simp only [endAt,task?_setTask,↓reduceIte] at found
      cases Option.some.inj found
      obtain ⟨before,prior,fields⟩ := kept.tasks _ _ was
      unfold childExecutable
      simp only [endAt,task?_setTask,↓reduceIte,Option.bind_some]
      change (mid.space? caller.space).bind (·.executable) = some 4
      rw [fields.1]
      exact
        (kept.exe before.space).trans (by simpa only [childExecutable,prior,Option.bind_some] using image)

    · have peer : mid.task? tid = some t := by simpa only [endAt,task?_setTask,actor,↓reduceIte] using found
      obtain ⟨before,was,fields⟩ := kept.tasks tid t peer
      have same := childExecutable_of_task (s := s) (u := u) (fun space => by rw [endAt]; exact kept.exe space)
        found was fields.1
      exact same.trans image

/-- While the archived child is in the engine, any task may take the run
edge. The parent header premise is needed only at its boot ingress. -/
theorem track_engine_peer_run {h s w tid i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (record : RecordedPhase h s tid .engine)
    (ingress : Control.selected s → s.RIP.toNat = 0x400b56 → outstandingChild h = none)
    (step : Engine.step P s (.run i) = .next u es) : ChildTrack rules (h ++ [⟨s,.run i,u,es⟩]) u := by
  have image : childExecutable s tid = some 4 := by
    obtain ⟨_,_,_,_,_,_,_,walk⟩ := record
    exact walk.last.2
  let e : Edge := ⟨s,.run i,u,es⟩
  have index : outstandingChild (h ++ [e]) = some tid := (outstandingChild_snoc h e).trans record.index
  exact (record.engine_step (e := e) index (outside_run mi image step) step).childTrack
    (headerNoChild_step_of_run inv mi machines past old.1 (fun _ _ => ingress) step)

/-- All accepted instruction attempts of the installed engine extend the
child track, including issue and signal delivery. -/
theorem track_engine_run {h s w tid i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (owner : KernelData.UserExecution s.external tid) (other : tid ≠ pid1)
    (image : childExecutable s tid = some 4) (step : Engine.step P s (.run i) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.run i,u,es⟩]) u := by
  have saved : taskResume? s tid = some (live s) := by
    simp [taskResume?,TaskAt.lookup owner.toTaskAt,Procs.user_of_isUser owner.user,owner.selected,live,Machine.ThreadContext.capture]
  have record := record_engine_of_resume inv mi old other image saved
  exact track_engine_peer_run inv mi machines past old record
    (fun on => (other (Option.some.inj (owner.selected.symm.trans on.1))).elim) step

/-- A switch preserves the image of every surviving task. If a default
delivery starts exit work, the engine moves to its own exit phase. -/
theorem track_engine_schedule {h s w tid picked u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (record : RecordedPhase h s tid .engine) (step : Engine.step P s (.schedule picked) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.schedule picked,u,es⟩]) u := by
  have image : childExecutable s tid = some 4 := by
    obtain ⟨_,_,_,_,_,_,_,walk⟩ := record
    exact walk.last.2
  let e : Edge := ⟨s,.schedule picked,u,es⟩
  have index : outstandingChild (h ++ [e]) = some tid := (outstandingChild_snoc h e).trans record.index
  have outside : Outside u tid := by
    intro task found
    have frame := (KernelFrame.schedule mi step).tasks
    obtain ⟨before,prior,fields⟩ := frame.tasks tid task found
    exact .inl ((childExecutable_of_task frame.exe found prior fields.1).trans image)
  exact (record.engine_step (e := e) index outside step).childTrack
    (headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step)

/-- A retry preserves the image of the caller and every surviving peer. A
collecting parent wait clears the history index, and a blocked parent cannot
be retrying fork. -/
theorem track_engine_resume {h s w tid retry u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (record : RecordedPhase h s tid .engine)
    (step : Engine.step P s (.resume retry answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.resume retry answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.resume retry answers,u,es⟩
  by_cases cleared : outstandingChild (h ++ [e]) = none
  · exact of_no_child cleared
  have index : outstandingChild (h ++ [e]) = some tid := by
    rw [outstandingChild_snoc]
    by_cases same : childAfter (outstandingChild h) e = outstandingChild h
    · exact same.trans record.index
    rcases changes_child same with ⟨args,n,seen,_⟩ | ⟨id,args,was,seen,arg,flags⟩
    · obtain ⟨id,task,entry,wait,found,phase,nr,_⟩ := Contracts.Attempt.call_resume (e := e) rfl seen
      change pid1 = retry at id
      subst retry
      exact (mi.pid1Ctx.blocked_number found phase nr.symm).elim
    · exact (cleared (by rw [outstandingChild_snoc,was]; simp [childAfter,seen,arg,flags])).elim
  have image : childExecutable s tid = some 4 := by
    obtain ⟨_,_,_,_,_,_,_,walk⟩ := record
    exact walk.last.2
  have outside : Outside u tid := by
    obtain ⟨_,_,actor,entry,wait,_,_,found,_,rows,_,_⟩ := (KernelFrame.resume mi step).trace
    intro t after
    by_cases same : tid = retry
    · subst retry
      exact .inl ((childExecutable_of_task rows.exe after found (rows.self t after).1).trans image)
    · obtain ⟨before,was,kept⟩ := rows.others tid t same after
      exact .inl ((childExecutable_of_task rows.exe after was kept.1).trans image)
  exact (record.engine_step (e := e) index outside step).childTrack
    (headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step)

/-- A completed common syscall preserves the surviving engine's image, including
when the parent is the caller. Only a collecting wait can clear this incarnation. -/
theorem track_engine_closed_reply {h s w tid caller answers u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (record : RecordedPhase h s tid .engine)
    {call : KernelData.PendingSyscall s.external caller} (pending : s.external.pendingSyscall? caller = some call)
    (closed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  by_cases cleared : outstandingChild (h ++ [e]) = none
  · exact of_no_child cleared
  obtain ⟨c,seen,who,r,ran,done_⟩ := SocketReply.pending_dispatch mi.seccomp call.selected
    (Option.isSome_of_eq_some pending) step
  cases who
  obtain ⟨actual,found,nr,args,_⟩ := Contracts.Attempt.call_reply (e := e) rfl seen
  cases Option.some.inj (pending.symm.trans found)
  simp only [nr,args,BitVec.ofNat_toNat] at ran
  have index : outstandingChild (h ++ [e]) = some tid := by
    rw [outstandingChild_snoc]
    by_cases same : childAfter (outstandingChild h) e = outstandingChild h
    · exact same.trans record.index
    rcases changes_child same with ⟨a,n,fork,_⟩ | ⟨id,a,was,wait,arg,flags⟩
    · have number := congrArg Call.nr (Option.some.inj (seen.symm.trans fork))
      change c.nr = 57 at number
      rw [← nr,number] at closed
      exact absurd closed (by decide)
    · exact (cleared (by rw [outstandingChild_snoc,was]; simp [childAfter,wait,arg,flags])).elim
  have safe := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have rows := (Handlers.closed safe mi.sockets (KernelFrame.callerTargets mi call)
    (KernelFrame.ioctlSite mi call) closed ran).1.replied
  obtain ⟨⟨_,ready,quiet⟩,_⟩ := KernelFrame.handlerKept mi pending ran
  have frame := rows.trans (KernelFrame.completion ready quiet done_).child.replied
  have image : childExecutable s tid = some 4 := by
    obtain ⟨_,_,_,_,_,_,_,walk⟩ := record
    exact walk.last.2
  have outside : Outside u tid := by
    intro t after
    obtain ⟨before,was,space,_⟩ := frame.tasks tid t after
    exact .inl ((childExecutable_of_task frame.exe after was space).trans image)
  exact (record.engine_step (e := e) index outside step).childTrack
    (headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
