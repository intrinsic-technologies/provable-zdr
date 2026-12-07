import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EngineReply
import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageParts
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitSource
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchBack

/-!
# The engine's exit replies

The reply that completes the engine's `exit_group` and the replies that advance its exit stages
leave the engine exiting or gone. No live engine row exists after them, no other child task exists,
and the step delivers no kill. Every row and cut is then retained as for the engine's other replies
(`engineReplyStep`). The current record's walk across the edge is a named premise:
`ExitGroupWalk` for the `exit_group` reply and `ExitStageWalk` for a stage.

The rows after the step come from two facts. An exit stage keeps the engine exiting:
`ExitFrame` (exit is terminal, taken as a premise). The `exit_group` reply of a live engine
leaves it exiting or gone and commits no SIGKILL status: `ExitGroupRows`.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection Extra.ChildTrack

set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

/-- A task that has begun exit before an edge receives no deadline kill on it. -/
theorem noDeliveryOfExiting {e : Edge} {tid : Tid} {t : Task} (found : e.before.external.task? tid = some t)
    (exiting : t.exitWork ≠ none) : Delivery tid e = false := by
  rw [Contracts.Attempt.deliveredKill_def,Contracts.Attempt.stillAlive_def]
  cases work : t.exitWork with
  | none => exact (exiting work).elim
  | some w => simp [found,work]

/-- The walk of the current record across the reply that completes the engine's `exit_group`
(`ExitGroupWalk`; plan: the paired solo reply with the same answers. Both sides take the same
branch of `Exit.group`: with `.yield` first both stage the exit and the ledger stays equal, with
equal exit work on both sides; otherwise both run every stage inline and publish the same exit,
since PID 1's SIGCHLD disposition queues no notification (`finish_child_cases`), and the new
source is `retiredSource`). -/
def ExitGroupWalk : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t saved},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint →
    Current h i q run.tid → runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .syscall saved →
    (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group →
    childExecutable j run.tid = some 4 →
    Engine.step P j (.reply answers) = .next finish events →
    ∃ past' next,
      ProjectionPrefix {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} joint loaded
        (run.steps ++ [⟨j,.reply answers,finish,events⟩]) past' next ∧
      NextSource {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} past' finish next

/-- The walk of the current record across a reply that advances the engine's exit stage. -/
def ExitStageWalk : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t work},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .exiting work →
    Engine.step P j (.reply answers) = .next finish events →
    ∃ past' next,
      ProjectionPrefix {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} joint loaded
        (run.steps ++ [⟨j,.reply answers,finish,events⟩]) past' next ∧
      NextSource {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} past' finish next

/-- `ExitStageWalk` while the solo exit is not yet paid: the two event logs agree
(`ExitStageUnpaid`; plan: the solo stages in lockstep, a solo schedule (`EdgeMatch.install`) and
then the same stage reply (`soloCleanup`, `soloRelease`, the notify stage publishing the same
exit). It needs more of the staged solo task than `NextSource.exitWork` keeps: its robust head,
the lone task and its terminal files). -/
def ExitStageUnpaid : Prop :=
  ∀ {h j w answers finish events i q run joint b req weights loaded past s t work},
    Invariant installed h j w → SourceFacts h j → Recorded h i q run joint → Current h i q run.tid →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    run.steps.flatMap Edge.events = past.flatMap Edge.events →
    j.external.current = some run.tid → j.external.task? run.tid = some t → t.phase = .exiting work →
    Engine.step P j (.reply answers) = .next finish events →
    ∃ past' next,
      ProjectionPrefix {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} joint loaded
        (run.steps ++ [⟨j,.reply answers,finish,events⟩]) past' next ∧
      NextSource {run with steps := run.steps ++ [⟨j,.reply answers,finish,events⟩]} past' finish next

/-- A paid solo exit: the pending exit site at the source gives each stage's resources, and the
release files come from `EngineReleaseFiles`. -/
theorem exitStageWalkOf (files : EngineReleaseFiles) (unpaid : ExitStageUnpaid) : ExitStageWalk := by
  intro h j w answers finish events i q run joint b req weights loaded past s t work
    inv src rec cur launch pre source current found phase step
  have mi := src.machine
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have child : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
  rcases pre.ledger with log | ⟨ran,atLast,paid,unseen,pwork⟩
  · exact unpaid inv src rec cur launch pre source log current found phase step
  · obtain ⟨_,facts⟩ := mi.procs
    obtain ⟨_,factsU⟩ := Fields.Procs.step_reply inv mi step
    have selected : ChildSink.selected run.tid ⟨j,.reply answers,finish,events⟩ = true := by
      simp [ChildSink.selected,current]
    have pend := source.paid _ _ atLast paid pwork ⟨j,.reply answers,finish,events⟩ rfl selected step
    obtain ⟨same,code⟩ := pend.work t work found phase
    subst same
    cases pend.site with
    | work found' phase' reply =>
      cases Option.some.inj (found.symm.trans found')
      cases Task.Phase.exiting.inj (phase.symm.trans phase')
      obtain ⟨_,_,stageFacts⟩ := reply answers rfl
      cases stage : work.stage with
      | cleanup =>
        simp only [stage] at stageFacts
        obtain ⟨store,robust,shared⟩ := stageFacts
        obtain ⟨table,reader,file,rel⟩ := files inv src rec cur found phase (by simp [stage])
        exact ⟨past,s,continueCleanupShared pre source paid mi current found phase stage code store robust
          shared rel step⟩
      | release =>
        simp only [stage] at stageFacts
        obtain ⟨table,reader,file,rel⟩ := stageFacts
        exact ⟨past,s,continueRelease pre source paid mi child current found phase stage code rel step⟩
      | notify =>
        exact ⟨past,s,continueNotification pre source paid mi child current found phase stage code step⟩
    | queued idle _ _ _ =>
      rw [current] at idle
      cases idle

/-- The reply that completes a live engine's `exit_group` leaves it exiting or gone and commits
no SIGKILL status. Proved by `exitGroupRows` (`ExitRows`). -/
def ExitGroupRows : Prop :=
  ∀ {h s w answers u es tid t saved}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some tid → tid ≠ pid1 → s.external.task? tid = some t → t.phase = .syscall saved →
    (Engine.syscallNumber saved.context).toNat = Llama2c.SYS_exit_group →
    Engine.step P s (.reply answers) = .next u es →
    (∀ t', u.external.task? tid = some t' → t'.exitWork ≠ none) ∧ Delivery tid ⟨s,.reply answers,u,es⟩ = false

/-- An exit reply of the current child: no live engine row after it and no kill delivery
retain the engine replay, given the current record's walk. -/
theorem exitReplyStepFromSource (frame : SourceImageFrame) {h s w answers u es tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (current : s.external.current = some tid)
    (child : tid ≠ pid1) (found : s.external.task? tid = some t)
    (noExec : ∀ x, executed ⟨s,.reply answers,u,es⟩ x = false)
    (step : Engine.step P s (.reply answers) = .next u es)
    (gone : ∀ t', u.external.task? tid = some t' → t'.exitWork ≠ none)
    (noDelivery : Delivery tid ⟨s,.reply answers,u,es⟩ = false)
    (walk : ∀ {i q run joint b req weights loaded past solo}, Recorded h i q run joint → Current h i q run.tid →
      runqLaunch gateElf b req weights run loaded → run.tid = tid →
      ProjectionPrefix run joint loaded run.steps past solo → NextSource run past s solo →
      ∃ past' next,
        ProjectionPrefix {run with steps := run.steps ++ [⟨s,.reply answers,u,es⟩]} joint loaded
          (run.steps ++ [⟨s,.reply answers,u,es⟩]) past' next ∧
        NextSource {run with steps := run.steps ++ [⟨s,.reply answers,u,es⟩]} past' u next) :
    EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have held := src.extra.replay
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have act : actor s (.reply answers) = some tid := by simp [actor,current]
  have calls (c : Call) (hc : (Edge.mk s (.reply answers) u es).call = some c) : c.tid ≠ pid1 := by
    have whoCall := call_actor hc
    rw [act] at whoCall
    rw [← Option.some.inj whoCall]
    exact child
  have memTid : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have outTid : outstandingChild h = some tid :=
    ((inv.endpoint.refined.lifetime.domain.task tid memTid).resolve_left child).symm
  have absentAt (x : Tid) (ne : x ≠ pid1) (other : x ≠ tid) : s.external.task? x = none := by
    cases row : s.external.task? x with
    | none => rfl
    | some _ =>
      have memX : x ∈ s.external.tasks :=
        Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
      have hx := (facts.domain.task x memX).resolve_left ne
      have ht := (facts.domain.task tid memTid).resolve_left child
      exact (other (Option.some.inj (hx.trans ht.symm))).elim
  have image (x : Tid) (ne : x ≠ pid1) : ImageStep ⟨s,.reply answers,u,es⟩ x :=
    frame inv src ne step (fun c n hc parent _ _ => calls c hc parent)
  have noLive (x : Tid) (t' : Task) (ne : x ≠ pid1) (row : u.external.task? x = some t')
      (live : t'.exitWork = none) : False := by
    by_cases same : x = tid
    · subst same
      exact gone t' row live
    · have absent := (image x ne).absent (absentAt x ne same)
      rw [absent] at row
      cases row
  apply retainedRowsStepWith inv held
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c hc parent => (calls c hc parent).elim)
  · intro x out'
    rw [outstandingChild_snoc,childAfter_other calls] at out'
    exact out'
  · intro x t' i' ne row live _ _
    exact (noLive x t' ne row live).elim
  · intro x t' ne row live _ _
    exact (noLive x t' ne row live).elim
  · intro x ne _ win
    apply ignoredCut win
    · change Option.any _ _ = false
      cases hc : (Edge.mk s (.reply answers) u es).call with
      | none => rfl
      | some c => simp [calls c hc]
    · by_cases same : x = tid
      · subst same
        exact noDelivery
      · exact noDeliveryOfAbsent (absentAt x ne same)
  · exact noExec
  · intro x t' ne row live _
    exact (noLive x t' ne row live).elim
  · intro x _ picked
    have same := selected_actor act picked
    subst same
    exact outTid
  · intro i' q' run' joint' b' req' weights' loaded' past' solo' rec' cur' launch' pre' source'
    have sameTid : run'.tid = tid := Option.some.inj (cur'.2.1.symm.trans outTid)
    have current' : s.external.current = some run'.tid := sameTid ▸ current
    have pick : appendSelected run' ⟨s,.reply answers,u,es⟩ =
        {run' with steps := run'.steps ++ [⟨s,.reply answers,u,es⟩]} := by
      simp [appendSelected,ChildSink.selected,current']
    rw [pick]
    exact walk rec' cur' launch' sameTid pre' source'

/-- `EngineReplyExit` from the two walks, the exit-stage frame and the `exit_group` rows. -/
theorem engineReplyExitOfFromSource (frame : SourceImageFrame) (kept : Sub.ChildExec.ImageParts.ExitFrame)
    (rows : ExitGroupRows) (group : ExitGroupWalk) (stage : ExitStageWalk) : EngineReplyExit := by
  intro h s w answers u es tid t inv src current child found image calls noExec step
  have mi := src.machine
  cases phase : t.phase with
  | syscall saved =>
    have number := calls saved phase
    obtain ⟨gone,noDelivery⟩ := rows inv src current child found phase number step
    exact exitReplyStepFromSource frame inv src current child found noExec step gone noDelivery
      (fun rec cur launch sameTid pre source => by
        subst sameTid
        exact group inv src rec cur launch pre source current found phase number
          (image (by simp [Task.exitWork,phase])) step)
  | exiting work =>
    have live : t.exitWork ≠ none := by simp [Task.exitWork,phase]
    have gone (t' : Task) (row : u.external.task? tid = some t') : t'.exitWork ≠ none := by
      obtain ⟨w',ph⟩ := kept inv mi child step t work found phase t' row
      simp [Task.exitWork,ph]
    exact exitReplyStepFromSource frame inv src current child found noExec step gone (noDeliveryOfExiting found live)
      (fun rec cur launch sameTid pre source => by
        subst sameTid
        exact stage inv src rec cur launch pre source current found phase step)
  | exec => exact (KernelFrame.noExecPhase mi found phase).elim
  | starting c a => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  | _ =>
    have pending : s.external.pendingSyscall? tid = none := by
      simp [KernelData.pendingSyscall?,current,found,phase] <;>
        (intro a _; rw [Option.some.inj ((TaskAt.lookup a).symm.trans found),phase]; rfl)
    simp [Engine.step,current,pending,found,phase] at step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
