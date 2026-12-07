import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay
import ProvableZdr.Gate.TraceProofs.EntrySchedules

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- A joint cleanup stage after the solo exit spends the pending work at the last observed
edge of the held prefix. The original solo decisions and final state remain the witnesses. -/
theorem advancePaid {run joint loaded past s} {e : Edge} {code}
    (p : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past e.before s)
    (seen : Event.exit run.tid.toProcessId code ∈ past.flatMap Edge.events)
    (unpublished : Event.exit run.tid.toProcessId code ∉ run.steps.flatMap Edge.events)
    (clear : NoChildNotification e) (selected : ChildSink.selected run.tid e = true)
    (actual : Engine.step P e.before e.decision = .next e.after e.events) :
    ProjectionPrefix run joint loaded (run.steps ++ [e]) past s :=
  p.advanceExited seen clear selected actual unpublished
    (fun last status hit paid work => source.paid last status hit paid work e rfl selected actual)

/-- A schedule of the selected child leaves the physical machine unchanged. When
the solo exit is already paid, the old ledger identifies the pending last edge
used by the source's release and notification evidence. -/
private theorem currentScheduleSource {run joint loaded past j solo}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past j solo) :
    NextSource {run with steps := run.steps ++ [currentSchedule j run.tid]} past j solo := by
  refine ⟨source.live,source.context,source.reply,source.waits,source.trap,source.input,source.exitWork,?_,source.output,source.files⟩
  intro last status hit paid _ e before selected actual
  have newest : currentSchedule j run.tid = last := by simpa using hit
  subst last
  have log : past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status] := by
    simpa [currentSchedule] using paid
  cases p.ledger with
  | equal same =>
    have sizes := congrArg List.length (same.trans log)
    simp at sizes
  | ahead _ old paidOld _ work =>
    have code := List.append_cancel_left (paidOld.symm.trans log)
    simp only [List.cons.injEq,Event.exit.injEq,true_and,and_true] at code
    cases code
    have site := source.paid _ _ old paidOld work e before selected actual
    exact ⟨before ▸ rfl,site.site,site.work⟩

/-- Retaining a schedule in user mode or at a saved syscall uses the unchanged
standalone state. The corresponding CPU relation supplies the live output pipe. -/
theorem advanceCurrentSchedule {run joint loaded past j solo u es t}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past j solo)
    (row : j.external.task? run.tid = some t)
    (phase : t.phase = .user ∨ ∃ entry, t.phase = .syscall entry)
    (current : j.external.current = some run.tid) (clear : j.external.notifyingChild = none)
    (step : Engine.step P j (.schedule run.tid) = .next u es) :
    let updated := {run with steps := run.steps ++ [⟨j,.schedule run.tid,u,es⟩]}
    ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past u solo := by
  obtain ⟨same,quiet⟩ := schedule_current current step
  subst u es
  have live : t.exitWork = none := by
    rcases phase with user | ⟨_,saved⟩
    · simp [Task.exitWork,user]
    · simp [Task.exitWork,saved]
  have sink : Llama2c.pipeBytes j run.sink = Llama2c.pipeBytes solo soloPorts.sink := by
    rcases phase with user | ⟨entry,saved⟩
    · exact (ChildMode.user_entry (source.context t row (.inl user)) (by simp [row,user])).ext.sink
    · exact (ChildMode.syscall_rel (saved := entry) (source.context t row (.inr (.inr ⟨entry,saved⟩)))
        (by simp [row,saved])).2.1.ext.sink
  have walk := p.advanceSchedule (e := currentSchedule j run.tid) (source.live _ row live) ⟨clear,clear⟩
    (by simp [ChildSink.selected]) step ⟨rfl,rfl,sink,sink⟩
  exact ⟨⟨walk.history,walk.sink,walk.ledger,walk.ends⟩,currentScheduleSource p source⟩

/-- Rescheduling the same child leaves both machines and the standalone log
unchanged. At an equal ledger the last observation supplies the sink even if
the child is already in staged exit work. -/
theorem advanceCurrentObservedSchedule {run joint loaded past j solo u es}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past j solo)
    (output : sinkAtEnd run.sink (Llama2c.pipeBytes joint run.sink) run.steps = Llama2c.pipeBytes j run.sink)
    (current : j.external.current = some run.tid) (clear : j.external.notifyingChild = none)
    (step : Engine.step P j (.schedule run.tid) = .next u es) :
    let updated := {run with steps := run.steps ++ [⟨j,.schedule run.tid,u,es⟩]}
    ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past u solo := by
  obtain ⟨same,quiet⟩ := schedule_current current step
  subst u es
  let e := currentSchedule j run.tid
  have picked : ChildSink.selected run.tid e = true := by simp [e,ChildSink.selected]
  have sink := output.symm.trans p.sink
  refine ⟨?_,currentScheduleSource p source⟩
  cases p.ledger with
  | equal same =>
    refine ⟨?_,?_,.equal ?_,p.ends⟩
    · simpa only [List.append_nil] using p.history.snoc (e := e) ⟨clear,clear⟩ picked step
        (.schedule solo rfl rfl rfl)
    · simpa [e,currentSchedule,sinkAtEnd] using sink
    · simpa [e,currentSchedule] using same
  | @ahead last status ran hit paid unseen work =>
    have extended := advancePaid (e := e) (code := status) p source (by simp [paid]) (unseen status) ⟨clear,clear⟩ picked step
    exact ⟨extended.history,extended.sink,extended.ledger,extended.ends⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
