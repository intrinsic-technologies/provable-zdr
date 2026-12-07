import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterContext
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterParent

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath KernelFrame
open Sub.SealSite.ChildGate

private def earlier (s : KernelState) (tid : Tid) : ParentRows.Observations :=
  ⟨fun ctx => taskResume? s tid = some (contextView ctx), fun e => taskResume? s tid = some (entryView e),
    fun e _ => taskResume? s tid = some (entryView e)⟩

private theorem start {s tid} : ParentRows.Rows (earlier s tid) tid s.external := by
  intro t hit
  cases ph : t.phase <;> first | trivial | exact (by simp [earlier,ParentRows.Observations.phase,taskResume?,hit,ph,contextView,entryView])

private theorem visible {s u tid r} (rows : ParentRows.Rows (earlier s tid) tid u.external)
    (running : ∀ t, u.external.task? tid = some t → t.phase = .user → u.external.current = some tid →
      taskResume? s tid = some (Extra.ChildTrack.live u))
    (shown : taskResume? u tid = some r) : taskResume? s tid = some r := by
  cases found : u.external.task? tid with
  | none => simp [taskResume?,found] at shown
  | some t =>
    have stored := rows _ found
    cases ph : t.phase <;> rw [ph] at stored <;> simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,ph] at shown
    all_goals first
      | cases shown; exact stored
      | split at shown <;> first | cases shown; exact running _ found ph (beq_iff_eq.mp (by assumption)) | contradiction
      | contradiction

private theorem peer_quiet {tid status e} (ex : executed e tid = false)
    (off : ∀ c, e.call = some c → c.tid ≠ tid) : preExecObservation tid status e = none := by
  cases seen : e.call with
  | none => simp [preExecObservation,ex,seen]
  | some c => simp [preExecObservation,ex,seen,off c seen,guard]

private theorem parent_completion {s u tid r es} (other : tid ≠ pid1)
    (saved : ParentRows.Rows (earlier s tid) tid r.kernel) (ready : Files.DeliveryReady r.kernel)
    (free : ∀ t, r.kernel.task? pid1 = some t → t.rseq = none)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp) (noExec : ∀ ip sp, r.outcome ≠ .executes ip sp)
    (ran : Engine.completeSyscall P s pid1 r = .next u es) :
    ParentRows.Rows (earlier s tid) tid u.external ∧ u.external.current ≠ some tid := by
  have nil_ : (none : Option Tid) ≠ some tid := nofun
  cases out : r.outcome with
  | returns value =>
    obtain ⟨c,delivery⟩ := returning_delivery out ran
    let m := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
    have row := (saved.set (k := r.kernel) (id := pid1) {c.task with phase := Task.Phase.user}
      (fun eq => (other eq.symm).elim))
    have atM : ParentRows.Rows (earlier s tid) tid m.external := row
    have good : Files.DeliveryReady m.external :=
      (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk ProvableZdr.Gate.Proof.Coverage.resumed_ready)
        (s := s) ready c _
    obtain ⟨_,found,_⟩ := pendingSyscall_lookup c
    have bare (t : Task) (hit : m.external.task? pid1 = some t) : t.rseq = none := by
      simp [m,Engine.resumeSyscall,task?_setTask] at hit; subst t; exact free c.task found
    obtain ⟨phases,pick⟩ := PhaseFrame.delivery good bare delivery
    refine ⟨atM.atFrame phases,?_⟩
    rcases pick with same | gone
    · exact fun eq => other (Option.some.inj (eq.symm.trans (same.trans c.selected)))
    · exact gone ▸ nil_
  | executes ip sp => exact (noExec ip sp out).elim
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked =>
    have refresh : ParentRows.Rows (earlier s tid) tid (Rseq.scheduleRefreshFor r.kernel pid1) :=
      saved.atFrame (PhaseFrame.modify r.kernel pid1 Rseq.scheduleRefresh (fun _ _ => rfl))
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    repeat' first | contradiction | (cases ran; first | exact ⟨saved,nil_⟩ | exact ⟨refresh,nil_⟩) | split at ran
  | exits =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i idle
    cases ran
    have cur : r.kernel.current = none := by
      cases sel : r.kernel.current <;> first | rfl | simp [sel] at idle
    exact ⟨saved,fun eq => nil_ (cur.symm.trans eq)⟩

theorem parent_reply {h s w u tid xs status a es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : outstandingChild h = some tid) (other : tid ≠ pid1) (cur : s.external.current = some pid1)
    (old : Positions s tid status xs) (step : Engine.step P s (.reply a) = .next u es) :
    Positions u tid status (xs ++ [⟨s,.reply a,u,es⟩]) := by
  let edge : Edge := ⟨s,.reply a,u,es⟩
  have quiet : preExecObservation tid status edge = none := peer_quiet
    (by simp [edge,executed,cur,Ne.symm other]) (by
      intro c called
      obtain ⟨ref,_,_⟩ := Contracts.Attempt.call_reply (e := edge) rfl called
      exact fun eq => other (eq ▸ Option.some.inj (ref.selected.symm.trans cur)))
  intro r shown
  apply Row.same _ (quiet_snoc quiet)
  apply old
  cases KernelFrame.reply src.machine step with
  | @syscall id call result pending ran done_ =>
    cases Option.some.inj (cur.symm.trans call.selected)
    have stored := ParentRows.stored_parent_call inv src index other start call ran
    obtain ⟨⟨_,ready,noRestore⟩,noExec⟩ := KernelFrame.handlerKept src.machine pending ran
    obtain ⟨rows,off⟩ := parent_completion other stored ready (handler_unregistered src.machine call ran pid1)
      noRestore (noExec rfl) done_
    exact visible rows (fun _ _ _ eq => (off eq).elim) shown
  | @exit id t work raw selected found ph =>
    cases Option.some.inj (cur.symm.trans selected)
    obtain ⟨_,first,_,alive,_⟩ := src.machine.pid1.pid1Process.task
    cases Option.some.inj (first.symm.trans found)
    simp [Task.exitWork,ph] at alive
  | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

theorem parent_resume {h s u tid xs status a es} (src : SourceFacts h s) (other : tid ≠ pid1)
    (old : Positions s tid status xs) (step : Engine.step P s (.resume pid1 a) = .next u es) :
    Positions u tid status (xs ++ [⟨s,.resume pid1 a,u,es⟩]) := by
  let edge : Edge := ⟨s,.resume pid1 a,u,es⟩
  have quiet : preExecObservation tid status edge = none := peer_quiet rfl (by
    intro c called
    exact fun eq => other (eq ▸ (Contracts.Attempt.call_resume (e := edge) rfl called).1))
  have rows := ParentRows.stored_parent_resume src.machine other start step
  obtain ⟨_,_,_,_,_,_,_,_,_,hist,_,_⟩ := (KernelFrame.resume src.machine step).trace
  obtain ⟨_,_,same⟩ := Resume.resume_cases step
  intro r shown
  apply Row.same _ (quiet_snoc quiet)
  apply old
  apply visible rows _ shown
  intro task hit ph cur
  obtain ⟨t,found,_,phase,_⟩ := hist.tasks _ _ hit
  have atS := hist.current _ cur
  have before : taskResume? s tid = some (Extra.ChildTrack.live s) := by
    simp [taskResume?,found,phase ph,atS,Extra.ChildTrack.live]; rfl
  have eqLive : Extra.ChildTrack.live u = Extra.ChildTrack.live s := by rw [same]; rfl
  rwa [eqLive]

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
