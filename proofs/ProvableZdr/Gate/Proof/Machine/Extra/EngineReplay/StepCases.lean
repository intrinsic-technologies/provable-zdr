import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentRun
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Steps
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Recent
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ChildPause
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CompletedChild
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkStartup
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkExit
import ProvableZdr.Gate.Proof.MachineProcsSteps
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- Selecting PID 1 again can always be skipped. A live child's own schedule
also preserves its replay in user mode, at a saved syscall, or immediately after
a retained edge of the same child. -/
def LiveSchedule (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  s.external.current = some tid ∧ (tid = pid1 ∨ LastSelected h s tid ∨ ∃ t, s.external.task? tid = some t ∧
    (t.phase = .user ∨ ∃ entry, t.phase = .syscall entry))

theorem scheduleCurrentLive {h j w u es tid} (inv : Invariant installed h j w) (mi : MachineInv j)
    (held : EngineReplay h j) (live : LiveSchedule h j tid) (step : Engine.step P j (.schedule tid) = .next u es) :
    EngineReplay (h ++ [⟨j,.schedule tid,u,es⟩]) u := by
  obtain ⟨current,phase⟩ := live
  have present : ∃ t, j.external.task? tid = some t := by
    cases row : j.external.task? tid with
    | some t => exact ⟨t,rfl⟩
    | none => rw [VM.engine_schedule_absent row] at step; contradiction
  obtain ⟨same,quiet⟩ := schedule_current current step
  subst u es
  let e := currentSchedule j tid
  have empty : e.events = [] := rfl
  have mon := monitorAtSilent (h := h) (e := e) rfl empty rfl
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply retainedStep (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · exact fun other win => ignoredCut win (by rfl) (noDeliveryOfRows empty rfl rfl)
  · exact fun _ => rfl
  · exact fun _ t _ row work image => ⟨t,row,work,image,Iff.rfl,fun ctx phase => ⟨ctx,phase⟩⟩
  · intro other lo picked
    have who : tid = other := beq_iff_eq.mp picked
    subst other
    have child : tid ≠ pid1 := by rintro rfl; contradiction
    obtain ⟨t,row⟩ := present
    exact ((inv.endpoint.refined.lifetime.domain.task tid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).resolve_left child).symm
  · intro i q run joint b req weights loaded past solo rec cur _ p source
    by_cases same : tid = run.tid
    · subst tid
      have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
      have child : run.tid ≠ pid1 := by intro atInit; rw [atInit] at lo; exact Nat.lt_irrefl 1 lo
      obtain ⟨_,procs⟩ := mi.procs
      refine ⟨past,solo,?_⟩
      have result : let updated := {run with steps := run.steps ++ [e]}
          ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past j solo := by
        rcases phase.resolve_left child with latest | ⟨t,row,on⟩
        · have windows := Launch.strictWindowInv_monAt installed h
            (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
          have open_ := (windows.win.open_iff _ _ rec.attempt).mpr cur.1
          exact advanceCurrentObservedSchedule p source (rec.lastOutput open_ cur latest) current procs.noNotification step
        · exact advanceCurrentSchedule p source row on current procs.noNotification step
      simpa only [appendSelected,List.filter_cons,List.filter_nil,ChildSink.selected,e,beq_self_eq_true,ite_true] using result
    · have skip : ChildSink.selected run.tid e = false := by simp [ChildSink.selected,e,same]
      simpa [appendSelected,skip] using (show ∃ past' next, ProjectionPrefix run joint loaded run.steps past' next ∧
        NextSource run past' j next from ⟨past,solo,p,source⟩)

/-- Accepted decisions still requiring a change to a live or newly seeded replay.
A network event needs handler-specific work only with the outstanding child selected
at a syscall with further handler reads. -/
inductive ReplayDecision (h : List Edge) (s : KernelState) : Decision → Prop where
  | run (input) {tid} (selected : s.external.current = some tid) (remaining : ¬ DirectChildRun s input)
      (parent : ¬ DirectParentRun s input) (retried : ¬ CompletedChildRun s input) :
      ReplayDecision h s (.run input)
  | reply (ans) {tid} (selected : s.external.current = some tid) : ReplayDecision h s (.reply ans)
  | schedule (tid) (change : ¬ LiveSchedule h s tid) : ReplayDecision h s (.schedule tid)
  | resume (tid ans) (peer : tid = pid1 ∨ childExecutable s tid ≠ some 4)
      (other : tid = pid1 ∨ ¬ ∃ t entry, s.external.task? tid = some t ∧ t.phase = .blocked entry .pause) :
      ReplayDecision h s (.resume tid ans)
  | network (id ev) {tid t} (child : outstandingChild h = some tid)
      (selected : s.external.current = some tid) (row : s.external.task? tid = some t)
      (pending : ∃ entry, t.phase = .syscall entry ∧ ¬ (t.signalPending = false ∧ Nonempty (StartupCall entry))) :
      ReplayDecision h s (.network id ev)

theorem stepOfDecisions {h s d u es w} (inv : Invariant installed h s w) (mi : MachineInv s) (held : EngineReplay h s)
    (stop : KernelStop h s) (safe : Llama2c.PrefixConfined engineElf) (accepted : Engine.step P s d = .next u es)
    (advance : ReplayDecision h s d → EngineReplay (h ++ [⟨s,d,u,es⟩]) u) :
    EngineReplay (h ++ [⟨s,d,u,es⟩]) u := by
  classical
  obtain ⟨_,procs⟩ := mi.procs
  cases d with
  | trigger id ans => rw [VM.engine_trigger_unarmed id ans mi.timers.unarmed] at accepted; contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid (Procs.no_external_zombie procs.parents mi.pid1.pid1Process)] at accepted
    contradiction
  | run input =>
    cases cur : s.external.current with
    | none => simp [Engine.step,cur,procs.noNotification] at accepted
    | some tid =>
      by_cases direct : DirectChildRun s input
      · exact directRunStep inv mi held direct accepted
      · by_cases parent : DirectParentRun s input
        · exact directParentStep inv mi stop held parent accepted
        · by_cases completed : CompletedChildRun s input
          · exact completedChildStep inv mi held completed accepted
          · exact advance (.run input cur direct parent completed)
  | reply ans =>
    cases cur : s.external.current with
    | none => simp [Engine.step,cur,procs.noNotification] at accepted
    | some tid => exact advance (.reply ans cur)
  | schedule tid =>
    by_cases live : LiveSchedule h s tid
    · exact scheduleCurrentLive inv mi held live accepted
    · exact advance (.schedule tid live)
  | resume tid ans =>
    by_cases peer : tid = pid1 ∨ childExecutable s tid ≠ some 4
    · by_cases child : tid = pid1
      · exact advance (.resume tid ans peer (.inl child))
      · by_cases paused : ∃ t entry, s.external.task? tid = some t ∧ t.phase = .blocked entry .pause
        · obtain ⟨t,entry,row,phase⟩ := paused
          exact childPauseStep inv mi held safe child row phase accepted
        · exact advance (.resume tid ans peer (.inr paused))
    · simp only [not_or] at peer
      rw [held.rejectResume safe peer.1 (Classical.byContradiction peer.2)] at accepted
      contradiction
  | network id ev =>
    by_cases pending : ∃ tid t, outstandingChild h = some tid ∧ s.external.current = some tid ∧
        s.external.task? tid = some t ∧ ((∃ entry, t.phase = .syscall entry) ∨ ∃ work, t.phase = .exiting work)
    · obtain ⟨tid,t,child,selected,row,⟨entry,ph⟩ | ⟨work,ph⟩⟩ := pending
      · by_cases ready : t.signalPending = false ∧ Nonempty (StartupCall entry)
        · obtain ⟨quiet,⟨call⟩⟩ := ready
          exact networkAtStartup inv mi held child selected row ph quiet call accepted
        · exact advance (.network id ev child selected row ⟨entry,ph,ready⟩)
      · exact networkAtSelectedExit inv mi stop held child selected row ph accepted
    · apply networkWithoutPendingReply mi held (fun record => recordedChild inv record) _ accepted
      intro tid t child selected row
      exact ⟨fun entry ph => pending ⟨tid,t,child,selected,row,.inl ⟨entry,ph⟩⟩,
        fun work ph => pending ⟨tid,t,child,selected,row,.inr ⟨work,ph⟩⟩⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
