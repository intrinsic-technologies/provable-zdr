import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Parts
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Fresh
import LinuxUserProofs.Process.ScheduleFrame
import ProvableZdr.Gate.Proof.AttestSiteRows
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Machine.Pid1Settled
import ProvableZdr.Gate.Proof.Network
import LinuxUserProofs.Process.SocketProjection
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The idle frame of the read-section walk

`idleFrame`: with no child outstanding, an accepted edge that is not a selected PID-1 instruction
and records no call is idle (`Idle`).

With PID 1 the only task (`ProcessDomain s.external none`), such an edge is one of three:

* a network decision, in any phase of PID 1 (`idle_network`);
* a schedule of PID 1 while it is current, in user mode or with a call pending, which changes
  nothing (`idle_stutter`);
* a schedule of PID 1 while the processor is idle and PID 1 is parked, which installs the parked
  context (`restored`, `idle_restore`).

Every other decision is rejected (`idle_cases`): a run needs PID 1 selected (`run_selected`); a
reply with no call recorded has no pending call; a resume with no call recorded has no blocked
target; triggers and external reaps are rejected (`Pid1Phase.trigger`, `Pid1Phase.reapExternal`);
there is no other task to schedule. In particular no idle edge makes a hidden context visible:
that is the completion of a pending or blocked call, a reply or resume that records a call. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open CallSetup

/-- PID 1's parked context `ctx` installed and selected: the successor of an idle processor's
schedule of the parked PID 1 (`TwoProcessFrame.schedule_idle_parked`). -/
private def restored (s : KernelState) (t : Task) (ctx : Machine.ThreadContext) : KernelState :=
  {ctx.installUser s with external :=
    ({s.external with current := some pid1} : KernelData).setTask pid1 {t with phase := .user}}

/-! ### Trace facts shared by every idle edge -/

private theorem child_stack {h : List Edge} {e : Edge} (noChild : outstandingChild h = none)
    (noCall : e.call = none) (nonrun : ∀ i, e.decision ≠ .run i) :
    outstandingChild (h ++ [e]) = none ∧ callStack (h ++ [e]) = callStack h := by
  refine ⟨?_, ?_⟩
  · rw [outstandingChild_snoc, noChild]
    simp [childAfter, noCall]
  · rw [callStack_snoc, stackChange_of_nonrun nonrun]
    rfl

/-! ### The three idle edges -/

/-- A network decision changes only the socket map and the open descriptions. -/
private theorem idle_network {h s id event u es} (mi : MachineInv s)
    (noChild : outstandingChild h = none) (step : Engine.step P s (.network id event) = .next u es) :
    Idle h ⟨s, .network id event, u, es⟩ := by
  have view := congrArg EngineSocketView.machine (EngineProjection.network_view step)
  change withoutNetworkObjects u = withoutNetworkObjects s at view
  have kept {α} (f : KernelState → α) :
      f (withoutNetworkObjects u) = f (withoutNetworkObjects s) := congrArg f view
  have htasks : u.external.tasks = s.external.tasks := kept (·.external.tasks)
  have hspaces : u.external.spaces = s.external.spaces := kept (·.external.spaces)
  have hback : u.external.backing = s.external.backing := kept (·.external.backing)
  have hfs : u.external.fileSystem = s.external.fileSystem := kept (·.external.fileSystem)
  have hft : u.external.fileTables = s.external.fileTables := kept (·.external.fileTables)
  have hnsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := kept (·.external.drivers.nsmRequests)
  have hscrub : Control.scrubContext u = Control.scrubContext s := kept Control.scrubContext
  have hes : es = [] := network_no_events mi.sockets step
  subst hes
  have hgb : ∀ a, Control.gateByte u a = Control.gateByte s a := fun a => by
    unfold Control.gateByte
    simp only [KernelData.task?, KernelData.space?, htasks, hspaces, hback]
  obtain ⟨child, stack⟩ := child_stack (e := ⟨s, .network id event, u, []⟩) noChild rfl
    (fun _ eq => by cases eq)
  have mon := Receive.monAt_snoc_silent (h := h) (e := ⟨s, .network id event, u, []⟩) rfl rfl
    (Receive.nsm_silent_of_eq hnsm)
  have full := monAt_snoc_quiet (h := h) (e := ⟨s, .network id event, u, []⟩) rfl rfl
    (Receive.nsm_silent_of_eq hnsm)
  refine ⟨rfl, mon.1, mon.2, hgb, ?_, child, stack, ?_, ?_, full⟩
  · intro off hr
    obtain ⟨r⟩ := hr
    obtain ⟨sock, hsock, henab⟩ := EngineProjection.network_enabled_of_step step
    obtain ⟨huEq, _⟩ := EngineProjection.network_step hsock henab step
    have hfdU : descriptorFile? u pid1 r.fd = some r.opened := by
      have hlook := r.lookup
      unfold descriptorFile? at hlook ⊢
      simp only [KernelData.task?, KernelData.fileTable?, htasks, hft]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hlook ⊢
      obtain ⟨tk, htk, tab, htab, ent, hent, hofd⟩ := hlook
      refine ⟨tk, htk, tab, htab, ent, hent, ?_⟩
      rw [huEq]
      exact LinuxLemmas.Fvpl.networkResult_preserves
        (P := fun k => k.openFiles.openFiles.get? ent.openFileId = some r.opened)
        _ _ _ hofd (fun k sid' next prior =>
          LinuxLemmas.Fvpl.network_file k sid' next prior
            (fun ep => by simp [r.target, OpenTarget.testEpoll]))
    exact ⟨⟨r.fd, r.opened, r.md, r.sz, r.ps, r.fdSmall,
      Receive.bytesAt_of_gateByte_eq r.fdBytes (by rw [Receive.littleBytes4_size]; decide)
        (fun i _ => hgb _),
      hfdU, r.target, r.writable, r.offset,
      by rw [hfs]; exact r.meta7, r.vm.congr hback (by rw [hfs]) hspaces,
      ⟨hback ▸ r.storage.cursor,
        fun sz' ps' hc => r.storage.contents sz' ps' (by rw [← hfs]; exact hc)⟩⟩⟩
  · intro ctx vis
    rw [hscrub] at vis
    exact vis
  · intro task entry found carries
    refine ⟨task, ?_, carries⟩
    simpa only [KernelData.task?, htasks] using found

/-- A schedule of the current PID 1 that returns the same state. -/
private theorem idle_stutter {h s} (noChild : outstandingChild h = none) :
    Idle h ⟨s, .schedule pid1, s, []⟩ := by
  obtain ⟨child, stack⟩ := child_stack (e := ⟨s, .schedule pid1, s, []⟩) noChild rfl
    (fun _ eq => by cases eq)
  have mon := Receive.monAt_snoc_silent (h := h) (e := ⟨s, .schedule pid1, s, []⟩) rfl rfl
    (Receive.nsm_silent_of_eq rfl)
  exact ⟨rfl, mon.1, mon.2, fun _ => rfl, fun _ ready => ready, child, stack, fun _ vis => vis,
    fun task _ found carries => ⟨task, found, carries⟩,
    monAt_snoc_quiet (h := h) (e := ⟨s, .schedule pid1, s, []⟩) rfl rfl (Receive.nsm_silent_of_eq rfl)⟩

private theorem capture_installUser (ctx : Machine.ThreadContext) (s : KernelState) :
    Machine.ThreadContext.capture (ctx.installUser s) = ctx := by
  cases ctx; rfl

/-- The restore of PID 1's parked context: only the installed registers, the selection and
PID 1's phase change, and the visible context is the parked one. -/
private theorem idle_restore {h s t ctx} (noChild : outstandingChild h = none)
    (found : s.external.task? pid1 = some t) (parked : t.phase = .parked ctx) :
    Idle h ⟨s, .schedule pid1, restored s t ctx, []⟩ := by
  let u := restored s t ctx
  have uTask : u.external.task? pid1 = some {t with phase := .user} := by
    simp [u, restored, task?_setTask]
  have hgb : ∀ a, Control.gateByte u a = Control.gateByte s a := fun a => by
    unfold Control.gateByte
    rw [uTask, found]
    rfl
  have uScrub : Control.scrubContext u = some ctx := by
    unfold Control.scrubContext
    rw [uTask]
    have cur : u.external.current = some pid1 := rfl
    simp only [cur, bind, Option.bind, beq_self_eq_true, guard, ite_true, pure]
    exact congrArg some (capture_installUser ctx s)
  have sScrub : Control.scrubContext s = some ctx := by
    simp [Control.scrubContext, found, parked, bind, Option.bind, pure]
  obtain ⟨child, stack⟩ := child_stack (e := ⟨s, .schedule pid1, u, []⟩) noChild rfl
    (fun _ eq => by cases eq)
  have mon := Receive.monAt_snoc_silent (h := h) (e := ⟨s, .schedule pid1, u, []⟩) rfl rfl
    (Receive.nsm_silent_of_eq rfl)
  have full := monAt_snoc_quiet (h := h) (e := ⟨s, .schedule pid1, u, []⟩) rfl rfl
    (Receive.nsm_silent_of_eq rfl)
  refine ⟨rfl, mon.1, mon.2, hgb, ?_, child, stack, ?_, ?_, full⟩
  · intro off hr
    obtain ⟨r⟩ := hr
    have hlook : descriptorFile? u pid1 r.fd = some r.opened := by
      have old := r.lookup
      unfold descriptorFile? at old ⊢
      rw [found] at old
      rw [uTask]
      exact old
    exact ⟨⟨r.fd, r.opened, r.md, r.sz, r.ps, r.fdSmall,
      Receive.bytesAt_of_gateByte_eq r.fdBytes (by rw [Receive.littleBytes4_size]; decide)
        (fun i _ => hgb _),
      hlook, r.target, r.writable, r.offset, r.meta7, r.vm.congr rfl rfl rfl,
      ⟨r.storage.cursor, r.storage.contents⟩⟩⟩
  · intro c vis
    change Control.scrubContext u = some c at vis
    rw [uScrub] at vis
    cases vis
    exact sScrub
  · intro task entry after carries
    change u.external.task? pid1 = some task at after
    rw [uTask] at after
    cases after
    rcases carries with same | ⟨_, same⟩ | ⟨_, same⟩ <;> cases same

/-! ### Classification -/

/-- With no child outstanding, an accepted edge that is not a selected PID-1 instruction and
records no call is a network decision, a stutter of the current PID 1, or the restore of PID 1's
parked context. -/
private theorem idle_cases {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (noChild : outstandingChild h = none) (step : Engine.step P s d = .next u es)
    (notRun : ∀ i, d = .run i → ¬ Control.selected s) (noCall : (Edge.mk s d u es).call = none) :
    (∃ id event, d = .network id event) ∨ (d = .schedule pid1 ∧ u = s ∧ es = []) ∨
    (∃ t ctx, d = .schedule pid1 ∧ s.external.task? pid1 = some t ∧ t.phase = .parked ctx ∧
      u = restored s t ctx ∧ es = []) := by
  have dom : ProcessDomain s.external none := noChild ▸ inv.endpoint.refined.lifetime.domain
  have missing {tid : Tid} (other : tid ≠ pid1) : s.external.task? tid = none := by
    cases row : s.external.task? tid with
    | none => rfl
    | some t => exact (other (dom.onlyTask _ _ row)).elim
  obtain ⟨task, found, gid, _, _⟩ := mi.pid1.pid1Process.task
  have settled := mi.pid1.settled task found
  obtain ⟨group, lookup, keep, _⟩ := mi.pid1.pid1Process.group
  have lives : (s.external.process? task.process).bind (·.groupExit) = none := by
    rw [gid, lookup]; exact keep
  obtain ⟨ref, atTarget, which⟩ := taskAt?_of_task? found
  cases d with
  | network id event => exact .inl ⟨id, event, rfl⟩
  | trigger file ans => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim
  | resume tid ans =>
    have reject := VM.engine_resume_notBlocked (p := P) (s := s) tid ans (by
      intro t row entry wait phase
      simp [Edge.call, row, phase, bind, Option.bind] at noCall)
    rw [reject] at step
    contradiction
  | run i =>
    cases cur : s.external.current with
    | none => simp [Engine.step, cur] at step
    | some tid =>
      by_cases who : tid = pid1
      · subst tid
        exact (notRun i rfl (run_selected cur step)).elim
      · simp [Engine.step, cur, KernelData.userExecution?, KernelData.taskAt?, missing who] at step
  | reply ans =>
    cases cur : s.external.current with
    | none =>
      have notify : s.external.notifyParent ans = none := by
        cases n : s.external.notifyingChild with
        | none => simp [KernelData.notifyParent, n]
        | some pid =>
          cases g : s.external.process? pid with
          | none => simp [KernelData.notifyParent, n, g]
          | some group =>
            simp [KernelData.notifyParent, n, g, dom.allGroupsLive inv.endpoint.pid1Process g]
      simp [Engine.step, cur, notify] at step
    | some tid =>
      have off : s.external.pendingSyscall? tid = none := by
        cases pend : s.external.pendingSyscall? tid with
        | none => rfl
        | some c => simp [Edge.call, cur, pend, bind, Option.bind] at noCall
      by_cases who : tid = pid1
      · subst tid
        rw [reply_rejected_of_settled cur mi.pid1.settled off] at step
        contradiction
      · simp [Engine.step, cur, KernelData.pendingSyscall?, KernelData.taskAt?, missing who] at step
  | schedule tid =>
    by_cases who : tid = pid1
    · subst tid
      right
      cases cur : s.external.current with
      | some c =>
        by_cases same : c = pid1
        · subst c
          left
          have outcomes : Engine.step P s (.schedule pid1) = .reject ∨
              Engine.step P s (.schedule pid1) = .next s [] := by
            cases phase : task.phase <;> simp [Engine.step, Engine.schedule, cur, atTarget, which, phase]
          rcases outcomes with rejected | same
          · rw [rejected] at step
            contradiction
          · rw [same] at step
            obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step
            exact ⟨rfl, rfl, rfl⟩
        · have good := settled.phase
          exfalso
          cases phase : task.phase <;> rw [phase] at good <;>
            first
            | exact good.elim
            | simp [Engine.step, Engine.schedule, cur, atTarget, which, phase, same, missing same,
                lives, Id.run, Pure.pure, Bind.bind] at step
      | none =>
        cases notice : s.external.notifyingChild with
        | some n => simp [Engine.step, cur, notice] at step
        | none =>
          have good := settled.phase
          cases phase : task.phase with
          | parked ctx =>
            right
            obtain ⟨rfl, rfl⟩ := TwoProcessFrame.schedule_idle_parked cur found phase
              (inv.endpoint.pid1Quiet.not_pending found) settled.notify lives step
            exact ⟨task, ctx, rfl, found, phase, rfl, rfl⟩
          | _ =>
            exfalso
            rw [phase] at good
            first
            | exact good.elim
            | simp [Engine.step, Engine.schedule, cur, notice, atTarget, which, phase, lives, Id.run,
                Pure.pure] at step
    · rw [VM.engine_schedule_absent (missing who)] at step
      contradiction

/-! ### The idle frame -/

theorem idleFrame : IdleFrame := by
  unfold IdleFrame
  intro h s w d u es inv mi noChild step notRun noCall
  rcases idle_cases inv mi noChild step notRun noCall with
    ⟨id, event, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨t, ctx, rfl, found, parked, rfl, rfl⟩
  · exact idle_network mi noChild step
  · exact idle_stutter noChild
  · exact idle_restore noChild found parked

end ProvableZdr.Gate.Proof.Pid1Entries
