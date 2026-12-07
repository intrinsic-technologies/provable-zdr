import ProvableZdr.Llama2c.Deploy.Admitted
import ProvableZdr.Gate.Contracts.Attempt
import ProvableZdr.Gate.Proof.FaithfulFacts
import ProvableZdr.Gate.TraceProofs.PublishedExit
import ProvableZdr.Gate.Proof.Release
import ProvableZdr.Gate.Contracts.Boot.Resources
import ProvableZdr.Gate.Contracts.Reply.Complete
import ProvableZdr.Gate.Contracts.Reply.ParserSocket
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Contracts.Reply.AuthenticatedReads
import ProvableZdr.Gate.Contracts.Reply.ReleaseWrite
import ProvableZdr.Gate.Contracts.Reply.PacketMonitor
import ProvableZdr.Gate.Contracts.Reply.WrapperIssue
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.CompleteReserved
import ProvableZdr.Gate.Contracts.Launch.ExecFiles
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Contracts.Launch.View
import ProvableZdr.Gate.Contracts.Launch.ExecReply
import ProvableZdr.Gate.Contracts.Launch.ExecTree
import ProvableZdr.Gate.Contracts.Launch.PipeEnds
import ProvableZdr.Gate.Contracts.Launch.MarkerControl
import ProvableZdr.Gate.Contracts.Launch.RecordedMarker
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerHistory
import ProvableZdr.Gate.Proof.Sub.ChildExec.PipeProjection
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Sub.ChildExec.Route
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecPath
import ProvableZdr.Gate.Proof.Sub.ChildExec.Reporter
import ProvableZdr.Gate.Proof.Sub.ChildExec.MarkerWriter
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecCwd
import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageExec
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecCwd
import ProvableZdr.Gate.Contracts.Launch.MarkerImage
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ResumeDispatch
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalReadEmpty
import ProvableZdr.Gate.Contracts.Launch.IssuedStatus
import ProvableZdr.Gate.Contracts.Launch.Inputs
import ProvableZdr.Gate.Contracts.Launch.Weights
import ProvableZdr.Gate.Contracts.Receive.LoadKeyLink
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs
import ProvableZdr.Gate.Proof.Faithful.Facts
import ProvableZdr.Gate.Proof.Faithful.ExitPublication
import ProvableZdr.Gate.Proof.Faithful.ForkProvenance
import ProvableZdr.Gate.Proof.Faithful.ResumePublication
import ProvableZdr.Gate.Proof.FaithfulReach
import ProvableZdr.Gate.Proof.Sub.KfSigkill.Transition
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.Fresh
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.CloseWalk
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeLeaf
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentTransition
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvHandlers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExitPublication
import ProvableZdr.Gate.Proof.Files.MetadataEdge
import ProvableZdr.Gate.Proof.Files.ModelPresent
import ProvableZdr.Gate.Proof.Files.ModelCreatedHistory
import ProvableZdr.Gate.Proof.Files.ModelData
import ProvableZdr.Gate.Proof.Files.ModelWriteFacts
import ProvableZdr.Gate.Proof.Files.WrittenWeightsFact
import ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
import ProvableZdr.Gate.Proof.Skeleton.ZdrInstance
import ProvableZdr.Gate.Proof.Sub.SealSite.ReplySeal
import ProvableZdr.Gate.Proof.Sub.ChildExec.NotifyExitGlobal
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterOrigin
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.Deploy

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Bound every machine-code contract to prefixes of the frozen /init under the installed model. -/
structure FromBoot (model : Model) (b : BootInput) (tr : Trace) : Prop where
  installed : installedModel = some model
  boot : BootOk model gateElf b
  execution : ∃ s ds, sBoot model gateElf b = some s ∧ tr = trace s ds

structure Emission (model : Model) (tr : Trace) (i : Nat) (q : Attempt)
    (f : Frame) (bytes : ByteArray) : Prop where
  index : (monitor model tr).attempts[i]? = some q
  emitted : q.emittedReply = some (f, bytes)

variable {model : Model} {b : BootInput} {tr : Trace} {i : Nat} {q : Attempt}
  {f : Frame} {bytes : ByteArray}

structure Authenticated (rx : Received) (i : Nat) (a : Inputs) : Prop where
  load : loadKeys rx = some (a.kw, a.keys, a.rest)
  weights : weightsOf rx = some (a.weights, a.reqs)
  request : RequestPath a.keys i 0 a.reqs a.req

def replyEnding (q : Attempt) : Ending :=
  match q.waited with
  | none => .notStarted
  | some st => observedEnding st (q.marker.bind (fun bs => bs[0]?))

/-- Each gate site case from the zdr obligations (`ZdrObligations.gateCase`), with the machine
invariant at the source (`reached_machineInv`). Faithful uses these instead of the legacy
`Crypto.LateCalls.covered` dispatch, so it shares the zdr site obligations. -/
theorem gateCase_zdr (site : Site) : GateCase site := fun h s w d inv net engine atSite =>
  ZdrInstance.obligations.gateCase site h s w d inv (reached_machineInv inv) net engine atSite

/-- The protocol step at any invariant state, from the zdr obligations' joint preservation. -/
theorem joint_step_zdr {h s w d} (inv : Invariant installed h s w) : Post installed h s w d :=
  ZdrInstance.obligations.preserves inv (reached_machineInv inv) d

/-- The invariant at the end of any boot trace, through the zdr obligations
(`joint_step_zdr`), without the legacy frame suppliers. -/
theorem FromBoot.invariantZdr (h : FromBoot model b tr) :
    ∃ s w, Invariant ProvableZdr.Gate.Proof.installed tr.edges s w := by
  have ident := Option.some.inj (h.installed.symm.trans installed_eq)
  subst model
  obtain ⟨s, ds, loaded, rfl⟩ := h.execution
  obtain ⟨pc, fds⟩ := GateContract.bootEntry h.boot loaded
  apply trace_endpoint _ ds (empty_invariant h.boot loaded pc fds (Control.boot loaded)
    (Cleanup.boot_pid1_signals_quiet loaded) (boot_pid1_process loaded) (boot_noKvm loaded)
    (boot_low_pages h.boot loaded))
  intro pre st cur inv d
  exact joint_step_zdr inv

theorem FromBoot.attemptRefinement (h : FromBoot model b tr) : AttemptRefinement model tr := by
  obtain rfl := Option.some.inj (h.installed.symm.trans installed_eq)
  obtain ⟨_, _, inv⟩ := h.invariantZdr
  exact AttemptRefinement.of_edges (a := history tr.edges) (b := tr) rfl inv.endpoint.refined.attempts

theorem GateContract.monitor_valid (h : FromBoot model b tr) : (monitor model tr).valid = true := by
  have ident := Option.some.inj (h.installed.symm.trans installed_eq)
  subst model
  obtain ⟨_,_,inv⟩ := h.invariantZdr
  exact inv.endpoint.monitor

/-- The protocol step at any invariant state (from the zdr obligations). -/
theorem joint_step_framed {h s w d} (inv : Invariant installed h s w) : Post installed h s w d :=
  joint_step_zdr inv

/-- The local step of the reachability induction: the machine half is `Held.step` and the
protocol half is the edge's effect at the source cursor. -/
theorem Held.advance {h e} (held : Held h e.before) (past : History.Earlier Held h) :
    History.Advance Held h e := by
  obtain ⟨s, d, u, es⟩ := e
  intro w inv accepted
  refine ⟨Held.step held (History.Earlier.toAt past) inv accepted, ?_⟩
  have post := joint_step_framed (d := d) inv
  unfold Post at post
  rw [accepted] at post
  exact post

theorem Held.bootPair {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : Invariant installed [] s {} ∧ Held [] s := by
  obtain ⟨pc, fds⟩ := GateContract.bootEntry ok loaded
  exact ⟨empty_invariant ok loaded pc fds (Control.boot loaded) (Cleanup.boot_pid1_signals_quiet loaded)
    (boot_pid1_process loaded) (boot_noKvm loaded) (boot_low_pages ok loaded), Held.boot ok loaded⟩

/-- The single history induction on a reached history (`History.jointHistory` with
`A := Held`): a protocol invariant, the carried facts and the archive of every earlier edge with
its effect. The reachability suppliers below are its projections. -/
theorem History.result {h s} (reach : Reached installed h s) :
    (∃ w, Invariant installed h s w) ∧ Held h s ∧ History.Earlier Held h :=
  History.jointHistory Held.bootPair (fun held past => Held.advance held past) reach

private theorem faithful_fields {h s} (reach : Reached installed h s) :
    ∃ w, Invariant installed h s w ∧ MachineInv s := by
  obtain ⟨⟨w, inv⟩, held, _⟩ := History.result reach
  exact ⟨w, inv, held.1⟩

/-- `Frame.exitProvenance`, case: a reply decision while some task is current. -/
theorem Frame.exitProvenance.replyCurrent (hist : List Edge) (s : KernelState) (u : KernelState)
    (es : List Event) (reach : Reached installed hist s) (w : Cursor)
    (inv : Invariant installed hist s w) (mi : MachineInv s) (answers : List Syscalls.Answer)
    (step : Engine.step P s (Decision.reply answers) = Step.Result.next u es)
    (calls : Contracts.Attempt.PermittedCalls installed (hist ++ [(Edge.mk s (Decision.reply answers) u es)]))
    (tid : Tid) (current : s.external.current = some tid) :
    NewExitPublication (Edge.mk s (Decision.reply answers) u es) :=
  KfSigkill.exit_reply_current faithful_fields hist s u es reach w inv mi answers step calls tid current

/-- Exit statuses and their events in this incarnation of the child. -/
theorem Frame.exitProvenance : Contracts.Attempt.ExitProvenance installed := by
  apply exitProvenance_of_new_publications
  intro hist s d u es reach kind step calls
  obtain ⟨w,inv,mi⟩ := faithful_fields reach
  cases d with
  | run inputs =>
    intro tid p st found published fresh
    exact (fresh (Frame.run_no_publication mi step tid.toProcessId st
      (Option.bind_eq_some_iff.mpr ⟨p,found,published⟩))).elim
  | reply answers =>
    cases current : s.external.current with
    | none =>
      cases pending : s.external.notifyingChild with
      | some pid => exact notify_reply_publication current pending step
      | none => simp [Engine.step,current,pending] at step
    | some tid =>
      exact Frame.exitProvenance.replyCurrent hist s u es reach w inv mi answers step calls tid
        current
  | schedule tid => exact Frame.schedule_no_publication mi (machineInv_step inv mi step) step
  | resume tid answers =>
    intro id p st found published fresh
    exact (fresh ((Frame.Publication.resume_rows mi step).retained id.toProcessId st
      (Option.bind_eq_some_iff.mpr ⟨p,found,published⟩))).elim
  | trigger | network | externalPipeEnd | reapExternal => contradiction

/-- `Frame.sigkillProvenance`, case: a reply decision while some task is current. -/
theorem Frame.sigkillProvenance.replyCurrent (hist : List Edge) (s : KernelState) (u : KernelState)
    (es : List Event) (tid : Tid) (p : Process)
    (past : Contracts.Attempt.PermittedCalls installed hist)
    (fork : ∃ i fork c, hist[i]? = some fork ∧ fork.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧ ∀ (j : Nat) (x : Edge), i ≤ j → hist[j]? = some x → (x.after.external.process? tid.toProcessId).isSome = true)
    (answers : List Syscalls.Answer) (reach : Reached installed hist s)
    (step : Engine.step P s (Decision.reply answers) = Step.Result.next u es)
    (allowed : ∀ (c : Call), (Edge.mk s (Decision.reply answers) u es).call = some c → permittedCall installed (Edge.mk s (Decision.reply answers) u es) c)
    (retained : u.external.process? tid.toProcessId = some p) (owner : Tid)
    (current : s.external.current = some owner) :
    ChildKillTransition tid (Edge.mk s (Decision.reply answers) u es) := by
  obtain ⟨_, inv, mi⟩ := faithful_fields reach
  refine KfSigkill.reply_current_transition KfSigkill.handlerExitFree hist s u es tid p inv mi ?_ fork
    answers reach step allowed retained owner current
  intro q born
  obtain ⟨j, e, c, pos, call, caller, nr, returned, _⟩ := born
  obtain ⟨_, source⟩ := inv.prefix j e pos
  exact (Frame.observed_fork_live source source.machineInv
    (reached_edge_step reach (List.mem_of_getElem? pos)) call caller nr returned).1

/-- `Frame.sigkillProvenance`, case: a schedule of a task other than the current one. -/
theorem Frame.sigkillProvenance.scheduleOther (hist : List Edge) (s : KernelState) (u : KernelState)
    (es : List Event) (tid : Tid) (p : Process)
    (past : Contracts.Attempt.PermittedCalls installed hist)
    (fork : ∃ i fork c, hist[i]? = some fork ∧ fork.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧ ∀ (j : Nat) (x : Edge), i ≤ j → hist[j]? = some x → (x.after.external.process? tid.toProcessId).isSome = true)
    (next : Tid) (reach : Reached installed hist s)
    (step : Engine.step P s (Decision.schedule next) = Step.Result.next u es)
    (allowed : ∀ (c : Call), (Edge.mk s (Decision.schedule next) u es).call = some c → permittedCall installed (Edge.mk s (Decision.schedule next) u es) c)
    (retained : u.external.process? tid.toProcessId = some p)
    (current : ¬s.external.current = some next) :
    ChildKillTransition tid (Edge.mk s (Decision.schedule next) u es) := by
  obtain ⟨_, inv, mi⟩ := faithful_fields reach
  apply KfSigkill.schedule_child_transition reach mi _ fork step retained
  intro q born
  obtain ⟨j, e, c, pos, call, caller, nr, returned, _⟩ := born
  obtain ⟨_, source⟩ := inv.prefix j e pos
  exact (Frame.observed_fork_live source source.machineInv
    (reached_edge_step reach (List.mem_of_getElem? pos)) call caller nr returned).1

/-- A run with an event reached the trap handler after the instruction attempt. -/
private theorem run_event_trap {s u : KernelState} {inputs es}
    (step : Engine.step P s (.run inputs) = .next u es) (event : es ≠ []) :
    ∃ (actor : Tid) (task : KernelData.UserExecution s.external actor) (mid : KernelState)
      (trap : Trap) (ref : KernelData.TaskAt mid.external actor),
      Attempt.run P s task inputs = .trap trap mid ∧
      Engine.trapped P mid ref trap inputs.failingFrameGrowths = .next u es := by
  obtain ⟨actor, t, current, row, user, space⟩ := LinuxUserProofs.VM.engine_run_user step
  obtain ⟨task, active, _⟩ := LinuxUserProofs.userExecution?_of current row user space
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, active] at step
  cases ran : Attempt.run P s task inputs with
  | reject | gap => simp [ran] at step
  | completed next =>
    cases ran ▸ step
    exact (event rfl).elim
  | syscall next =>
    cases caller : next.external.userExecution? actor <;>
      simp [ran, caller, Engine.enterSyscall] at step
    exact (event step.2).elim
  | trap trap mid =>
    cases lookup : mid.external.taskAt? actor with
    | none => simp [ran, lookup] at step
    | some ref => exact ⟨actor, task, mid, trap, ref, ran, by simpa only [ran, lookup] using step⟩

/-- The instruction preceding trap handling preserves the child's signal observations. -/
private theorem run_transition_of_attempt {s mid u : KernelState} {inputs es tid proc}
    (before : s.external.process? tid.toProcessId = some proc)
    (after : mid.external.process? tid.toProcessId = some proc)
    (task : (mid.external.task? tid).map taskSignalView = (s.external.task? tid).map taskSignalView)
    (handled : ChildKillTransition tid ⟨mid, .run inputs, u, es⟩) :
    ChildKillTransition tid ⟨s, .run inputs, u, es⟩ := by
  obtain ⟨alive, dying⟩ :=
    (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.alive_dying_of_retained_views)
      after before task
  have delivered :
      (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill) tid ⟨mid, .run inputs, u, es⟩ =
      (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill) tid ⟨s, .run inputs, u, es⟩ :=
    congrArg (fun a => a && _) alive
  constructor
  · intro live
    exact ⟨alive ▸ (handled.alive live).1, rfl⟩
  · intro marked fresh
    have sent := (handled.first marked (dying.trans fresh)).2.1
    contradiction
  · intro seen
    exact handled.delivery (delivered.trans seen)
  · intro core old
    apply handled.persists core
    change (mid.external.process? tid.toProcessId).bind Process.groupExit = _
    simpa only [after, before] using old

/-- Ordinary instructions preserve the child observations. A synchronous child trap stages
the hardware signal while preserving any earlier SIGKILL commitment. -/
private theorem run_child_transition {hist : List Edge} {s u : KernelState} {inputs es tid p}
    (mi : MachineInv s) (bounds : ∀ q, ContinuousFork hist q → 1 < q.val)
    (step : Engine.step P s (.run inputs) = .next u es) (fork : ContinuousFork hist tid)
    (retained : u.external.process? tid.toProcessId = some p) :
    ChildKillTransition tid ⟨s, .run inputs, u, es⟩ := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  by_cases silent : es = []
  · subst es
    have provenance := run_provenance_of_traps (h := hist) platform (fun mid _ ref trap _ _ done_ =>
      (LinuxUserProofs.trapped_ne_next_nil P mid ref trap inputs.failingFrameGrowths u done_).elim) step
    exact provenance.child tid p fork retained
  obtain ⟨actor, task, mid, trap, ref, ran, done_⟩ := run_event_trap step silent
  obtain ⟨proc, sig, found, child, staged⟩ := accepted_trap_groupExit mi task ran ref done_
  obtain ⟨_, sourceFacts⟩ := mi.procs
  have facts := (sourceFacts.attempt platform inputs task (.inr (.inr ⟨trap, ran⟩))).1
  have row : mid.external.task? actor = some ref.task := Option.get_mem ref.present
  have leader := facts.leaders actor ref.task row
  have domain := Procs.domain_of_child_group facts (id := actor)
    (fun eq => child (leader.trans (congrArg Tid.toProcessId eq))) (leader ▸ found)
  have onlyChild (q : Tid) (born : ContinuousFork hist q)
      (present : (u.external.process? q.toProcessId).isSome = true) : q = actor := by
    apply continuous_child_of_domain domain bounds q born
    -- The mapped leader status records whether the process exists even when its status is none.
    have kept := congrArg Option.isSome (startGroupExit_leader mid.external ref.task.process
      q.toProcessId proc (.killed sig true) (mid.external.threadsInOrder ref.task.process))
    simp only [Option.isSome_map] at kept
    exact kept.symm.trans (by simpa only [staged] using present)
  obtain rfl := onlyChild tid fork (Option.isSome_of_eq_some retained)
  have groups := (Files.attempt_processes platform inputs task (.inr (.inr ⟨trap, ran⟩))).2.1
  have initial : s.external.process? ref.task.process = some proc := by
    simpa only [KernelData.process?, groups] using found
  apply run_transition_of_attempt (leader ▸ initial) (leader ▸ found)
    (attempt_signalFrame platform.signalFrame _ inputs task (.inr (.inr ⟨trap, ran⟩))).symm
  have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2 (_, ref.task) member
  simp only [Bool.and_eq_true] at valid
  have live := valid.1.1.1.1.1.2
  change (mid.external.process? ref.task.process).any (·.exitStatus.isNone) = true at live
  rw [found] at live
  have unpublished := Option.isNone_iff_eq_none.mp ((Procs.exit_isNone proc).symm.trans live)
  have parent := (InitSame.attempt platform inputs task (.inr (.inr ⟨trap, ran⟩))).process
    mi.pid1.pid1Process mi.pid1.settled
  cases gap : Signal.pastEndGap mid.external ref.task trap with
  | true => simp [Engine.trapped, found, gap] at done_
  | false =>
    cases signal : (if Signal.pastEndFault mid.external ref.task trap then some Signal.SIGBUS
        else Signal.trapSignal trap mid) with
    | none => simp [Engine.trapped, found, gap, signal] at done_
    | some n =>
      have unhandled := LinuxUserProofs.forcedHandler_of_disposition (task := ref.task)
        (mi.defaultActions _ proc initial n)
      exact (unhandled_child_trap_provenance (d := .run inputs) ref trap _ parent (leader ▸ child)
        leader found unpublished gap signal unhandled onlyChild done_).child _ p fork retained

/-- `Frame.sigkillProvenance`, case: a run decision.
`faithful_fields` supplies the reached invariant. At each archived fork,
`Invariant.machineInv` and `Frame.observed_fork_live` give the child PID bound. -/
theorem Frame.sigkillProvenance.run (hist : List Edge) (s : KernelState) (u : KernelState)
    (es : List Event) (tid : Tid) (p : Process)
    (past : Contracts.Attempt.PermittedCalls installed hist)
    (fork : ∃ i fork c, hist[i]? = some fork ∧ fork.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧ ∀ (j : Nat) (x : Edge), i ≤ j → hist[j]? = some x → (x.after.external.process? tid.toProcessId).isSome = true)
    (inputs : StepInputs) (reach : Reached installed hist s)
    (step : Engine.step P s (Decision.run inputs) = Step.Result.next u es)
    (allowed : ∀ (c : Call), (Edge.mk s (Decision.run inputs) u es).call = some c → permittedCall installed (Edge.mk s (Decision.run inputs) u es) c)
    (retained : u.external.process? tid.toProcessId = some p) :
    ChildKillTransition tid (Edge.mk s (Decision.run inputs) u es) := by
  obtain ⟨_, inv, mi⟩ := faithful_fields reach
  apply run_child_transition mi _ step fork retained
  intro q born
  obtain ⟨j, e, c, pos, call, caller, nr, returned, _⟩ := born
  obtain ⟨_, source⟩ := inv.prefix j e pos
  exact (Frame.observed_fork_live source source.machineInv
    (reached_edge_step reach (List.mem_of_getElem? pos)) call caller nr returned).1

/-- `Frame.sigkillProvenance`, case: a resume decision. -/
theorem Frame.sigkillProvenance.resume (hist : List Edge) (s : KernelState) (u : KernelState)
    (es : List Event) (tid : Tid) (p : Process)
    (past : Contracts.Attempt.PermittedCalls installed hist)
    (fork : ∃ i fork c, hist[i]? = some fork ∧ fork.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧ ∀ (j : Nat) (x : Edge), i ≤ j → hist[j]? = some x → (x.after.external.process? tid.toProcessId).isSome = true)
    (owner : Tid) (answers : List Syscalls.Answer) (reach : Reached installed hist s)
    (step : Engine.step P s (Decision.resume owner answers) = Step.Result.next u es)
    (allowed : ∀ (c : Call), (Edge.mk s (Decision.resume owner answers) u es).call = some c → permittedCall installed (Edge.mk s (Decision.resume owner answers) u es) c)
    (retained : u.external.process? tid.toProcessId = some p) :
    ChildKillTransition tid (Edge.mk s (Decision.resume owner answers) u es) := by
  obtain ⟨_, inv, mi⟩ := faithful_fields reach
  exact KfSigkill.resume_child_transition mi
    (KfSigkill.noBlockedKill_of_stop inv.sourceFacts.extra.stop mi.pid1Ctx) step retained

/-- Delivered deadline SIGKILL and the corresponding published status. -/
theorem Frame.sigkillProvenance : Contracts.Attempt.SigkillProvenance installed := by
  apply sigkillProvenance_of_transitions
  · intro hist edge c tid reach step _ call caller number returned
    obtain ⟨w,inv,mi⟩ := faithful_fields reach
    exact (Frame.observed_fork_live inv mi step call caller number returned).2.2
  · rintro hist ⟨s,d,u,es⟩ tid p reach step past allowed fork retained
    cases d with
    | trigger f a => exact environment_childKillTransition step (.inr (.inl ⟨f,a,rfl⟩)) retained
    | network id ev => exact environment_childKillTransition step (.inl ⟨id,ev,rfl⟩) retained
    | externalPipeEnd _ => external_pipe_end
    | reapExternal pid => exact environment_childKillTransition step (.inr (.inr ⟨pid,rfl⟩)) retained
    | reply answers =>
      cases current : s.external.current with
      | none =>
        cases pending : s.external.notifyingChild with
        | some pid => exact (notify_reply_provenance current pending step).child tid p fork retained
        | none => simp [Engine.step,current,pending] at step
      | some owner =>
        exact Frame.sigkillProvenance.replyCurrent hist s u es tid p past fork answers reach step
          allowed retained owner current
    | schedule next =>
      by_cases current : s.external.current = some next
      · exact (schedule_current_provenance current step).child tid p fork retained
      · exact Frame.sigkillProvenance.scheduleOther hist s u es tid p past fork next reach step
          allowed retained current
    | run inputs =>
      exact Frame.sigkillProvenance.run hist s u es tid p past fork inputs reach step allowed
        retained
    | resume owner answers =>
      exact Frame.sigkillProvenance.resume hist s u es tid p past fork owner answers reach step
        allowed retained

/-- The reached fork, wait site and pre-exec child outcomes. -/
theorem GateContract.childOutcome : Contracts.Attempt.ChildOutcome installed := by
  have reached {h s} (reach : Reached installed h s) : ∃ w, Invariant installed h s w := by
    let obligations := ZdrInstance.obligations
    obtain ⟨w,inv,_⟩ := Reached.jointFields (field := MachineInv)
      (fun ok load => obligations.bootInv _ _ ok load) (fun ok load => obligations.bootMachine _ _ ok load)
      (fun _ _ _ inv mi d => obligations.preserves inv mi d) (fun inv mi step => obligations.machineStep inv mi step) reach
    exact ⟨w,inv⟩
  let reporter : Sub.ChildExec.ReporterExitOrigin := Sub.ChildExec.reporterExitOrigin
  intro h s boot
  exact Sub.ChildExec.childOutcome_of_channels Engine.prefixConfined (fun reach => reached reach)
    (Sub.ChildExec.noVoluntaryExits_of_cases reporter (Sub.ChildExec.notifyExitOrigin_of_reporter reporter)) boot

private theorem FromBoot.childFacts (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {tid : Tid} (child : q.child = some tid) : Contracts.Attempt.ChildFacts tr q tid := by
  obtain rfl := Option.some.inj (h.installed.symm.trans installed_eq)
  obtain ⟨_,_,inv⟩ := h.invariantZdr
  exact Contracts.Attempt.childFacts h.installed h.boot h.execution (fun edge mem => (inv.edges edge mem).permitted)
    Frame.exitProvenance Frame.sigkillProvenance GateContract.childOutcome e.index e.emitted child

theorem GateContract.reply_prefix (h : FromBoot model b tr) (e : Emission model tr i q f bytes) :
    bytes.isEmpty = false ∧ bytes.toList <+: f.encode.toList := by
  obtain ⟨pos,prefixEq⟩ := Contracts.Reply.monitor_prefixes model tr
    (GateContract.monitor_valid h) i q e.index f bytes e.emitted
  constructor
  · change (bytes.size == 0) = false
    simp [Nat.ne_of_gt pos]
  · have b := congrArg (fun (x : ByteArray) => x.data.toList) prefixEq
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.sub_zero, List.drop_zero] at b
    rw [packed_list,packed_list,b]
    exact List.take_prefix ..

private theorem covered_at_prefix (site : Site) : GateCase site := gateCase_zdr site

/-- `GateContract.complete_reply`, case: the PID-1 session write of a frame already reserved at the cursor tail is at a writing site. -/
theorem GateContract.complete_reply.reserved (b : BootInput) (tr : Trace) (f : Frame)
    (tag : f.kind = 130) (h : FromBoot installed b tr) (mem : f ∈ sessionFrames installed.vsock tr)
    (last : KernelState) (cursor : Cursor) (inv : Invariant installed tr.edges last cursor)
    (valid : (monitor installed tr).valid = true) (pre : List Edge) (edge : Edge) (post : List Edge)
    (split : tr.edges = pre ++ edge :: post)
    (absent : ¬f ∈ sessionFrames installed.vsock { edges := pre, gap := none })
    (present : f ∈ sessionFrames installed.vsock { edges := pre ++ [edge], gap := none })
    (w : Cursor) (source : Invariant installed pre edge.before w) (afterCursor : Cursor)
    (after : Invariant installed (pre ++ [edge]) edge.after afterCursor) (id : Nat)
    (payload : ByteArray) (actor : edge.actor = some pid1)
    (stream : SocketOp.stream id payload ∈ List.filterMap installed.vsock.output edge.events)
    (positive : payload ≠ ByteArray.empty)
    (session : ∃ pre_1 post, List.filterMap installed.vsock.output edge.events = pre_1 ++ SocketOp.stream id payload :: post ∧ List.lookup id (channels (vsockOut installed.vsock (history pre) ++ List.map (fun x => (edge.actor, x)) pre_1)).active = some 5000)
    (c : Call) (file : OpenFile) (call : edge.call = some c) (who : c.tid = pid1)
    (fileAt : edge.callFile c = some file)
    (step : Engine.step P edge.before edge.decision = Step.Result.next edge.after edge.events)
    (entry : SyscallEntry) (entryPre : List Edge) (entryEdge : Edge) (entryBody : List Edge)
    (interval : Contracts.Reply.EntryInterval pre entry entryPre entryEdge entryBody)
    (saved : Contracts.Reply.UsesWriteEntry edge entry)
    (number : c.nr = (Engine.syscallNumber entry.context).toNat)
    (arguments : c.args = Engine.syscallArguments entry.context) (write : c.nr = 1)
    (reserved : w.tail = some f) :
    (siteAt pre edge.before).writes :=
  Sub.ParkedPid1.reserved_writes tag covered_at_prefix GateContract.reachedDescriptorAt source step
    after.endpoint.monitor absent stream positive session call who fileAt interval saved number
    arguments write reserved

theorem GateContract.complete_reply (h : FromBoot model b tr) (mem : f ∈ sessionFrames model.vsock tr)
    (tag : f.kind = 0x82) : ∃ i q, Emission model tr i q f f.encode := by
  obtain rfl := Option.some.inj (h.installed.symm.trans installed_eq)
  obtain ⟨last,cursor,inv⟩ := h.invariantZdr
  have valid : (monitor installed tr).valid = true := inv.endpoint.monitor
  obtain ⟨i,q,idx,full⟩ := Contracts.Reply.complete_of_boundary valid mem (by
    intro pre edge post split absent present
    obtain ⟨w,source⟩ := inv.prefix pre.length edge (by simp [split])
    rw [split,show (pre ++ edge :: post).take pre.length = pre by simp] at source
    obtain ⟨afterCursor,after⟩ := Contracts.Reply.after_edge inv split
    obtain ⟨id,payload,actor,stream,positive,session⟩ := Contracts.Reply.parser_session_stream absent present
    obtain ⟨c,file,call,who,fileAt⟩ := Contracts.Reply.stream_file after.endpoint.monitor actor stream
    have step := reached_edge_step inv.reached (show edge ∈ tr.edges by simp [split])
    obtain ⟨entry,entryPre,entryEdge,entryBody,interval,saved,number,arguments⟩ :=
      Contracts.Reply.packet_entry source (Contracts.Reply.parent_dispatch source call who step)
    have write := number.trans (GateContract.positiveStreamWrite source step call who stream positive saved)
    have owner : (siteAt pre edge.before).writes := by
      by_cases reserved : w.tail = some f
      · exact GateContract.complete_reply.reserved b tr f tag h mem last cursor inv valid pre edge
          post split absent present w source afterCursor after id payload actor stream positive
          session c file call who fileAt step entry entryPre entryEdge entryBody interval saved
          number arguments write reserved
      have fresh : f ∉ planned installed pre w := by
        cases tail : w.tail <;> simp_all [planned,ne_comm]
      rw [Contracts.Reply.owner_of_reservation source step actor tag fresh present (covered_at_prefix _)]
      simp [Site.writes]
    have hist := Contracts.Reply.prior_to_parent_call source.reached call who
    obtain ⟨_,_,_,_,_,_,_,_,p⟩ := (source.endpoint.refined.wire hist).sending
      edge.decision edge.after edge.events c owner call who write
    exact Contracts.Reply.complete_session_write source p call actor write after.endpoint.channels.sockets
      after.endpoint.monitor absent present tag)
  exact ⟨i,q,idx,full⟩

/-- The session LOAD key and the first NSM reply are those of the received stream. -/
theorem GateContract.load_key_link (h : FromBoot model b tr) (e : Emission model tr i q f bytes) :
    Contracts.Reply.LoadKeyLink tr := by
  obtain rfl := Option.some.inj (h.installed.symm.trans installed_eq)
  obtain ⟨_, _, inv⟩ := h.invariantZdr
  exact Receive.load_key_link_of_ctx (fun i => (reached_machineInv i).pid1Ctx) covered_at_prefix inv e.index

theorem GateContract.authenticated_inputs (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    (secret : Crypto.AtCall Crypto.secretOp) (pub : Crypto.AtCall Crypto.publicOp) (sec1 : Crypto.AtCall Crypto.sec1Op) (dh : Crypto.AtCall Crypto.ecdhOp)
    (extract : Crypto.AtCall Crypto.extractOp) (expand : Crypto.AtCall Crypto.expandOp) (opens : Crypto.AtCall Crypto.openOp) : ∃ a, Authenticated (received model tr) i a := by
  obtain rfl := Option.some.inj (h.installed.symm.trans installed_eq)
  obtain ⟨kw, keys, rest, weights, reqs, req, loaded, chunks, request⟩ :=
    Contracts.Reply.inputs_of_attempt e.index (GateContract.load_key_link h e)
  exact ⟨⟨kw, keys, rest, weights, reqs, req⟩, loaded, chunks, request⟩

theorem GateContract.reply_seal_call (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {a : Inputs} (auth : Authenticated (received model tr) i a) :
    (Crypto.AtCall Crypto.sealOp) → i < 2^64 ∧ ∃ ct, Hpke.gcmSeal a.keys.rep (nonce 0 i) repAAD (frameOf (replyEnding q) q.output) = some ct ∧
      f = ⟨0x82, Hpke.be 8 i ++ ct⟩ := by
  intro _
  refine ⟨Contracts.Reply.request_index_bound auth.request,?_⟩
  obtain rfl := Option.some.inj (h.installed.symm.trans installed_eq)
  obtain ⟨_,_,inv⟩ := h.invariantZdr
  -- the monitor route: the emitted frame is the session's seal of the attempt's record
  obtain ⟨kw,keys,rest,loaded,sealed⟩ := Sub.SealSite.ReplyFrame.reply_frame (GateContract.load_key_link h e)
    (fun _ _ at_ => Sub.SealSite.ReplyFrame.once_of_outcome h.boot h.execution
      (fun edge mem => (inv.edges edge mem).permitted) GateContract.childOutcome
      Contracts.Attempt.wait_reap_step e.index e.emitted at_) e.index e.emitted
  obtain rfl : keys = a.keys := by
    have same := loaded.symm.trans auth.load
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    exact same.2.1
  have ending : Sub.SealSite.ReplyFrame.ending q = replyEnding q := by
    unfold Sub.SealSite.ReplyFrame.ending replyEnding
    cases q.waited <;> rfl
  rw [ending] at sealed
  exact Sub.SealSite.ReplyFrame.sealRep_some sealed

structure Collected (tr : Trace) (q : Attempt) (run : ChildRun) (st : UInt32) : Prop where
  projection : childProjection tr q = some run
  child : q.child = some run.tid
  inputClosed : q.inputClosed = true
  release : q.releaseSleep = true
  killSleep : q.killSleep = true
  drained : q.drained = true
  marker : q.marker = some .empty
  waited : q.waited = some st
  kill : ∃ k, q.kill = some k

inductive Outcome (tr : Trace) (q : Attempt) : Prop where
  | parent (release : q.releaseSleep = true) (failed : q.parentFailed = true)
      (child : q.child = none) (waited : q.waited = none)
  | setup (tid : Tid) (byte : UInt8) (st : UInt32) (release : q.releaseSleep = true)
      (child : q.child = some tid) (marker : q.marker = some (octets [byte])) (waited : q.waited = some st)
      (drained : q.drained = true) (neverExec : ∀ e ∈ attemptEdges tr q, executed e tid = false)
      (exited : (attemptEdges tr q).any (fun e => !(childExits tid e).isEmpty) = true)
  | loader (st : UInt32) (waited : q.waited = some st) (marker : q.marker = some .empty)
      (segv : st.toNat % 128 = Signal.SIGSEGV) (empty : q.output = .empty) (death : LoaderDeathFor tr q)
  | exited (run : ChildRun) (st : UInt32) (col : Collected tr q run st) (zero : st.toNat % 128 = 0)
      (started : run.jointStart.isSome = true)
      (exit : .exited (UInt8.ofNat (st.toNat / 256)).toNat ∈ run.steps.flatMap (childExits run.tid))
  | signal (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
      (signal : st.toNat % 128 ≠ 0) (natural : st.toNat % 128 ≠ Signal.SIGKILL)
      (started : run.jointStart.isSome = true)
      (exit : ∃ core, .killed (st.toNat % 128) core ∈ run.steps.flatMap (childExits run.tid))
  | deadline (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
      (killed : st.toNat % 128 = Signal.SIGKILL) (deadline : DeadlineKilled tr q run.tid)

private theorem attempt_processes (h : FromBoot model b tr) (e : Emission model tr i q f bytes) :
    AttemptProcesses (attemptEdges tr q) q := by
  exact h.attemptRefinement.processes i q e.index

theorem GateContract.parent_failure (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    (noChild : q.child = none) : q.releaseSleep = true ∧ q.parentFailed = true ∧ q.waited = none :=
  Contracts.Attempt.parent_failure_monitor e.index e.emitted noChild

theorem GateContract.wait_and_marker (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {tid : Tid} (child : q.child = some tid) :
    ∃ st, q.waited = some st ∧ q.releaseSleep = true ∧ q.drained = true ∧
      (q.marker = some .empty ∨ ∃ byte, q.marker = some (octets [byte])) :=
  Contracts.Attempt.wait_and_marker e.index e.emitted child

/-- `GateContract.marker_excludes_exec`, case: `fresh`, the status pipe is empty right after the fork. -/
theorem GateContract.marker_excludes_exec.fresh (b : BootInput) (tr : Trace) (i : Nat) (q : Attempt)
    (f : Frame) (bytes : ByteArray) (tid : Tid) (child : q.child = some tid) (byte : UInt8)
    (marker : q.marker = some (octets [byte]))
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s)
    (h : FromBoot installed b tr) (e : Emission installed tr i q f bytes) (last : KernelState)
    (w : Cursor) (bootLast : KernelState)
    (boot : Contracts.Attempt.BootPrefix installed tr.edges bootLast) (prior : List Edge)
    (fork : Edge) (suffix : List Edge) (c : Call) (status : PipeId) (j : Nat) (read : Edge)
    (reader : Call) (file : OpenFile) (cut : attemptEdges tr q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (childPid : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (pipe : q.pipes[2]? = some status) (atRead : suffix[j]? = some read)
    (observed : read.call = some reader) (parent : reader.tid = pid1) (rd : reader.nr = 0)
    (capacity : reader.args.arg3 ≠ 0) (opened : read.callFile reader = some file)
    (target : file.target = OpenTarget.pipe status) (one : reader.result = some 1)
    (buffer : returnedBytes read reader reader.args.arg2 = some (octets [byte]))
    (priorWait : ∀ (x : Edge), x ∈ prior → ∀ (c : Call), x.call = some c → c.tid = pid1 → c.nr ≠ 61)
    (other : tid ≠ pid1) (n : Nat) (n_def : n = q.finishAt.getD tr.edges.length + 1)
    (base : List Edge) (base_def : base = List.take (q.beginAt + 1) (List.take n tr.edges))
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) last w)
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))
    (invFull : Invariant installed tr.edges last w) (forkCursor : Cursor)
    (forkInv : Invariant installed (base ++ prior) fork.before forkCursor)
    (forkPrefix : List.take (base ++ prior).length (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) = base ++ prior)
    (forkBefore : Reached installed (base ++ prior) fork.before)
    (forkStep : Engine.step P fork.before fork.decision = Step.Result.next fork.after fork.events)
    (forkAfter : Reached installed (base ++ prior ++ [fork]) fork.after)
    (hvalid : (monAt installed tr.edges).valid = true)
    (hsq : ∀ (k : Nat), k < tr.edges.length → Launch.Send82Quiet (monAt installed (List.take k tr.edges)))
    (start : AttemptBeginNoChild base) (noFork : AttemptPriorForksFail prior)
    (empty : outstandingChild (base ++ prior) = none) :
    Llama2c.pipeBytes fork.after status = [] := by
  exact Sub.Pid1OpenSites.Marker.fresh_of (fun inv => inv.sourceFacts)
    Sub.Pid1OpenSites.Marker.statusEmptyAtClose e.index cut call who forkNr childPid lo pipe n_def
    base_def hist forkInv forkStep hvalid hsq

private theorem markerPipeNonempty {k : KernelData} {id : PipeId}
    (emptyResult : KfSigkill.NoBytes k id → (1 : Int) ≤ 0) :
    ∃ q, k.pipe? id = some q ∧ q.isEmpty = false := by
  apply Classical.byContradiction
  intro none_
  apply (by decide : ¬(1 : Int) ≤ 0)
  apply emptyResult
  intro q row
  cases eq : q.isEmpty with
  | true => simp [List.isEmpty_iff.mp eq]
  | false => exact (none_ ⟨q, row, eq⟩).elim

private theorem markerReplyCopy {h s w answers u es c file id}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (number : c.nr = 0) (cap : c.args.arg3 ≠ 0)
    (opened : (Edge.mk s (.reply answers) u es).callFile c = some file)
    (target : file.target = .pipe id) (one : c.result = some 1) :
    Sub.KfProvenance.EdgeCopy ⟨s,.reply answers,u,es⟩ id c.args.arg2 := by
  obtain ⟨r, raw, finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen parent
  obtain ⟨ref, pending, nr, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  have typed : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    simpa only [nr, args, BitVec.ofNat_toNat, BitVec.setWidth_eq] using raw
  have init := (Fields.Pid1.replyHandler_transfer inv mi ref pending
    (by rw [← nr, number]; decide) typed).1
  rw [number] at raw
  have selected := ref.selected.trans (congrArg some parent)
  have look : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some file := by
    simpa [Edge.callFile, parent] using opened
  have live := markerPipeNonempty (fun empty =>
    KfSigkill.reply_nonpositive inv mi step seen parent number opened target empty one)
  obtain ⟨q, row, nonempty⟩ := live
  obtain ⟨v, out, _⟩ := Sub.KfChild.reply_read_value selected look target row nonempty cap raw
  have value := (Cleanup.completed_reply_observation seen out
    (fun t found => init.quiet.not_pending (parent ▸ found)) (parent ▸ finish)).1
  have eq : v = 1 := BitVec.toInt_inj.mp (by simpa using Option.some.inj (value.symm.trans one))
  exact Sub.KfProvenance.edgeCopy_issued (c := c) inv mi selected look target raw (eq ▸ out) finish

private theorem markerResumeCopy {h s w answers u es c file id}
    (inv : Invariant installed h s w) (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some c) (number : c.nr = 0)
    (opened : (Edge.mk s (.resume pid1 answers) u es).callFile c = some file)
    (target : file.target = .pipe id) (one : c.result = some 1) :
    Sub.KfProvenance.EdgeCopy ⟨s,.resume pid1 answers,u,es⟩ id c.args.arg2 := by
  obtain ⟨_, t, entry, wait, source, blocked, nr, args, _⟩ := Contracts.Attempt.call_resume rfl seen
  have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (nr.symm.trans number)
  have live := markerPipeNonempty (fun empty =>
    KfSigkill.resume_nonpositive mi stop step seen number opened target empty one)
  obtain ⟨q, row, nonempty⟩ := live
  have operands := stop.pid1WaitArgs source blocked
  have matchRead : ∃ fd len, wait = .pipeRead fd c.args.arg2 len := by
    cases wait with
    | pipeRead fd addr len =>
      exact ⟨fd, len, by rw [args, operands.2.2]⟩
    | socket sock =>
      cases sock with
      | vsock v =>
        have valid := List.all_eq_true.mp stop.sockets.1 (pid1,t)
          (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr source)
        simp only [Task.heldWait, blocked] at valid
        cases v <;>
          simp only [Edge.callFile,source,Task.heldWait,blocked,Wait.references,SocketWait.references,
            List.head?_cons,Option.bind_eq_bind,Option.bind_some,Std.TreeMap.get?_eq_getElem?] at opened <;>
          simp [SocketTable.socketWaitValid,SocketTable.waitSocket?,opened,target] at valid
    | _ => simp_all [Extra.KernelStop.ParentWaitArgs]
  obtain ⟨fd, len, rfl⟩ := matchRead
  exact Sub.KfProvenance.edgeCopy_resumed inv mi step seen one source blocked opened target row nonempty

/-- `GateContract.marker_excludes_exec`, case: `peek`, the marker byte is at the head of the status pipe at some point of the suffix. -/
theorem GateContract.marker_excludes_exec.peek (b : BootInput) (tr : Trace) (i : Nat) (q : Attempt)
    (f : Frame) (bytes : ByteArray) (tid : Tid) (child : q.child = some tid) (byte : UInt8)
    (marker : q.marker = some (octets [byte]))
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s)
    (h : FromBoot installed b tr) (e : Emission installed tr i q f bytes) (last : KernelState)
    (w : Cursor) (bootLast : KernelState)
    (boot : Contracts.Attempt.BootPrefix installed tr.edges bootLast) (prior : List Edge)
    (fork : Edge) (suffix : List Edge) (c : Call) (status : PipeId) (j : Nat) (read : Edge)
    (reader : Call) (file : OpenFile) (cut : attemptEdges tr q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (childPid : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (pipe : q.pipes[2]? = some status) (atRead : suffix[j]? = some read)
    (observed : read.call = some reader) (parent : reader.tid = pid1) (rd : reader.nr = 0)
    (capacity : reader.args.arg3 ≠ 0) (opened : read.callFile reader = some file)
    (target : file.target = OpenTarget.pipe status) (one : reader.result = some 1)
    (buffer : returnedBytes read reader reader.args.arg2 = some (octets [byte]))
    (priorWait : ∀ (x : Edge), x ∈ prior → ∀ (c : Call), x.call = some c → c.tid = pid1 → c.nr ≠ 61)
    (other : tid ≠ pid1) (n : Nat) (n_def : n = q.finishAt.getD tr.edges.length + 1)
    (base : List Edge) (base_def : base = List.take (q.beginAt + 1) (List.take n tr.edges))
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) last w)
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))
    (invFull : Invariant installed tr.edges last w) (forkCursor : Cursor)
    (forkInv : Invariant installed (base ++ prior) fork.before forkCursor)
    (forkPrefix : List.take (base ++ prior).length (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) = base ++ prior)
    (forkBefore : Reached installed (base ++ prior) fork.before)
    (forkStep : Engine.step P fork.before fork.decision = Step.Result.next fork.after fork.events)
    (forkAfter : Reached installed (base ++ prior ++ [fork]) fork.after)
    (hvalid : (monAt installed tr.edges).valid = true)
    (hsq : ∀ (k : Nat), k < tr.edges.length → Launch.Send82Quiet (monAt installed (List.take k tr.edges)))
    (start : AttemptBeginNoChild base) (noFork : AttemptPriorForksFail prior)
    (empty : outstandingChild (base ++ prior) = none)
    (fresh : Llama2c.pipeBytes fork.after status = []) :
    ∃ upto pipe, upto ≤ suffix.length ∧ (MarkerHistory.stateAt fork.after suffix upto).external.pipe? status = some pipe ∧ pipe.peek 1 = [byte] := by
  apply Sub.KfProvenance.marker_at_dispatch inv atRead parent one buffer
  intro histRead cursor atSource actual
  obtain ⟨s, dec, u, events⟩ := read
  cases dec with
  | reply ans =>
    exact markerReplyCopy atSource (rmi atSource.reached) actual observed parent rd capacity opened target one
  | resume owner ans =>
    obtain rfl := (Contracts.Attempt.call_resume rfl observed).1.symm.trans parent
    exact markerResumeCopy atSource (rmi atSource.reached) atSource.sourceFacts.extra.stop
      actual observed rd opened target one
  | _ => simp [Edge.call] at observed

/-- `GateContract.marker_excludes_exec`, case: `writer`, the edge that puts the marker byte into the status pipe is the child's pre-exec marker write. -/
theorem GateContract.marker_excludes_exec.writer (b : BootInput) (tr : Trace) (i : Nat)
    (q : Attempt) (f : Frame) (bytes : ByteArray) (tid : Tid) (child : q.child = some tid)
    (byte : UInt8) (marker : q.marker = some (octets [byte]))
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s)
    (h : FromBoot installed b tr) (e : Emission installed tr i q f bytes) (last : KernelState)
    (w : Cursor) (bootLast : KernelState)
    (boot : Contracts.Attempt.BootPrefix installed tr.edges bootLast) (prior : List Edge)
    (fork : Edge) (suffix : List Edge) (c : Call) (status : PipeId) (j : Nat) (read : Edge)
    (reader : Call) (file : OpenFile) (cut : attemptEdges tr q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (childPid : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (pipe : q.pipes[2]? = some status) (atRead : suffix[j]? = some read)
    (observed : read.call = some reader) (parent : reader.tid = pid1) (rd : reader.nr = 0)
    (capacity : reader.args.arg3 ≠ 0) (opened : read.callFile reader = some file)
    (target : file.target = OpenTarget.pipe status) (one : reader.result = some 1)
    (buffer : returnedBytes read reader reader.args.arg2 = some (octets [byte]))
    (priorWait : ∀ (x : Edge), x ∈ prior → ∀ (c : Call), x.call = some c → c.tid = pid1 → c.nr ≠ 61)
    (other : tid ≠ pid1) (n : Nat) (n_def : n = q.finishAt.getD tr.edges.length + 1)
    (base : List Edge) (base_def : base = List.take (q.beginAt + 1) (List.take n tr.edges))
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) last w)
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))
    (invFull : Invariant installed tr.edges last w) (forkCursor : Cursor)
    (forkInv : Invariant installed (base ++ prior) fork.before forkCursor)
    (forkPrefix : List.take (base ++ prior).length (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) = base ++ prior)
    (forkBefore : Reached installed (base ++ prior) fork.before)
    (forkStep : Engine.step P fork.before fork.decision = Step.Result.next fork.after fork.events)
    (forkAfter : Reached installed (base ++ prior ++ [fork]) fork.after)
    (hvalid : (monAt installed tr.edges).valid = true)
    (hsq : ∀ (k : Nat), k < tr.edges.length → Launch.Send82Quiet (monAt installed (List.take k tr.edges)))
    (start : AttemptBeginNoChild base) (noFork : AttemptPriorForksFail prior)
    (empty : outstandingChild (base ++ prior) = none)
    (fresh : Llama2c.pipeBytes fork.after status = [])
    (peek : ∃ upto pipe, upto ≤ suffix.length ∧ (MarkerHistory.stateAt fork.after suffix upto).external.pipe? status = some pipe ∧ pipe.peek 1 = [byte]) :
    ∀ (i : Nat) (e : Edge), suffix[i]? = some e → ¬byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix i) status → byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix (i + 1)) status → preExecObservation tid status e = some PreExecOutcome.markerWritten := by
  exact Sub.PhaseWindows.writer_of_child_growth (Sub.ChildExec.childPipeGrowth Engine.prefixConfined)
    e.index cut call who forkNr childPid lo pipe n_def base_def inv hist hvalid hsq empty

/-- `GateContract.marker_excludes_exec`, case: `reporter`, the child stays outside the reporter once outside or once it executes. -/
theorem GateContract.marker_excludes_exec.reporter (b : BootInput) (tr : Trace) (i : Nat)
    (q : Attempt) (f : Frame) (bytes : ByteArray) (tid : Tid) (child : q.child = some tid)
    (byte : UInt8) (marker : q.marker = some (octets [byte]))
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s)
    (h : FromBoot installed b tr) (e : Emission installed tr i q f bytes) (last : KernelState)
    (w : Cursor) (bootLast : KernelState)
    (boot : Contracts.Attempt.BootPrefix installed tr.edges bootLast) (prior : List Edge)
    (fork : Edge) (suffix : List Edge) (c : Call) (status : PipeId) (j : Nat) (read : Edge)
    (reader : Call) (file : OpenFile) (cut : attemptEdges tr q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (childPid : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (pipe : q.pipes[2]? = some status) (atRead : suffix[j]? = some read)
    (observed : read.call = some reader) (parent : reader.tid = pid1) (rd : reader.nr = 0)
    (capacity : reader.args.arg3 ≠ 0) (opened : read.callFile reader = some file)
    (target : file.target = OpenTarget.pipe status) (one : reader.result = some 1)
    (buffer : returnedBytes read reader reader.args.arg2 = some (octets [byte]))
    (priorWait : ∀ (x : Edge), x ∈ prior → ∀ (c : Call), x.call = some c → c.tid = pid1 → c.nr ≠ 61)
    (other : tid ≠ pid1) (n : Nat) (n_def : n = q.finishAt.getD tr.edges.length + 1)
    (base : List Edge) (base_def : base = List.take (q.beginAt + 1) (List.take n tr.edges))
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) last w)
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))
    (invFull : Invariant installed tr.edges last w) (forkCursor : Cursor)
    (forkInv : Invariant installed (base ++ prior) fork.before forkCursor)
    (forkPrefix : List.take (base ++ prior).length (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) = base ++ prior)
    (forkBefore : Reached installed (base ++ prior) fork.before)
    (forkStep : Engine.step P fork.before fork.decision = Step.Result.next fork.after fork.events)
    (forkAfter : Reached installed (base ++ prior ++ [fork]) fork.after)
    (hvalid : (monAt installed tr.edges).valid = true)
    (hsq : ∀ (k : Nat), k < tr.edges.length → Launch.Send82Quiet (monAt installed (List.take k tr.edges)))
    (start : AttemptBeginNoChild base) (noFork : AttemptPriorForksFail prior)
    (empty : outstandingChild (base ++ prior) = none)
    (fresh : Llama2c.pipeBytes fork.after status = [])
    (peek : ∃ upto pipe, upto ≤ suffix.length ∧ (MarkerHistory.stateAt fork.after suffix upto).external.pipe? status = some pipe ∧ pipe.peek 1 = [byte])
    (writer : ∀ (i : Nat) (e : Edge), suffix[i]? = some e → ¬byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix i) status → byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix (i + 1)) status → preExecObservation tid status e = some PreExecOutcome.markerWritten) :
    ∀ (i : Nat) (e : Edge), suffix[i]? = some e → MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid ∨ executed e tid = true → MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix (i + 1)) tid := by
  exact Sub.ChildExec.reporter_of_frame Sub.ChildExec.imageStepFrame inv hvalid hsq e.index
    cut n_def base_def hist call who forkNr childPid lo pipe empty fresh peek writer

/-- `GateContract.marker_excludes_exec`, case: `beforeReporter`, the marker write happens before the child leaves the reporter. -/
theorem GateContract.marker_excludes_exec.beforeReporter (b : BootInput) (tr : Trace) (i : Nat)
    (q : Attempt) (f : Frame) (bytes : ByteArray) (tid : Tid) (child : q.child = some tid)
    (byte : UInt8) (marker : q.marker = some (octets [byte]))
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s)
    (h : FromBoot installed b tr) (e : Emission installed tr i q f bytes) (last : KernelState)
    (w : Cursor) (bootLast : KernelState)
    (boot : Contracts.Attempt.BootPrefix installed tr.edges bootLast) (prior : List Edge)
    (fork : Edge) (suffix : List Edge) (c : Call) (status : PipeId) (j : Nat) (read : Edge)
    (reader : Call) (file : OpenFile) (cut : attemptEdges tr q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (childPid : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (pipe : q.pipes[2]? = some status) (atRead : suffix[j]? = some read)
    (observed : read.call = some reader) (parent : reader.tid = pid1) (rd : reader.nr = 0)
    (capacity : reader.args.arg3 ≠ 0) (opened : read.callFile reader = some file)
    (target : file.target = OpenTarget.pipe status) (one : reader.result = some 1)
    (buffer : returnedBytes read reader reader.args.arg2 = some (octets [byte]))
    (priorWait : ∀ (x : Edge), x ∈ prior → ∀ (c : Call), x.call = some c → c.tid = pid1 → c.nr ≠ 61)
    (other : tid ≠ pid1) (n : Nat) (n_def : n = q.finishAt.getD tr.edges.length + 1)
    (base : List Edge) (base_def : base = List.take (q.beginAt + 1) (List.take n tr.edges))
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) last w)
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))
    (invFull : Invariant installed tr.edges last w) (forkCursor : Cursor)
    (forkInv : Invariant installed (base ++ prior) fork.before forkCursor)
    (forkPrefix : List.take (base ++ prior).length (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) = base ++ prior)
    (forkBefore : Reached installed (base ++ prior) fork.before)
    (forkStep : Engine.step P fork.before fork.decision = Step.Result.next fork.after fork.events)
    (forkAfter : Reached installed (base ++ prior ++ [fork]) fork.after)
    (hvalid : (monAt installed tr.edges).valid = true)
    (hsq : ∀ (k : Nat), k < tr.edges.length → Launch.Send82Quiet (monAt installed (List.take k tr.edges)))
    (start : AttemptBeginNoChild base) (noFork : AttemptPriorForksFail prior)
    (empty : outstandingChild (base ++ prior) = none)
    (fresh : Llama2c.pipeBytes fork.after status = [])
    (peek : ∃ upto pipe, upto ≤ suffix.length ∧ (MarkerHistory.stateAt fork.after suffix upto).external.pipe? status = some pipe ∧ pipe.peek 1 = [byte])
    (writer : ∀ (i : Nat) (e : Edge), suffix[i]? = some e → ¬byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix i) status → byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix (i + 1)) status → preExecObservation tid status e = some PreExecOutcome.markerWritten)
    (reporter : ∀ (i : Nat) (e : Edge), suffix[i]? = some e → MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid ∨ executed e tid = true → MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix (i + 1)) tid) :
    ∀ (i : Nat) (e : Edge), suffix[i]? = some e → preExecObservation tid status e = some PreExecOutcome.markerWritten → ¬MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid := by
  obtain ⟨_,atFork⟩ := Contracts.Reply.after_edge inv (pre := base ++ prior) (e := fork) rfl
  have channels := Extra.ChildTrack.marker_birth atFork.extra.childTrack empty hvalid hsq e.index cut n_def base_def
    hist call who forkNr childPid (by omega) pipe (by have := (List.getElem?_eq_some_iff.mp atRead).1; omega)
  intro k edge ix marked
  exact Extra.ChildTrack.marker_before_engine inv hvalid hsq e.index cut n_def base_def hist call who forkNr childPid
    (by omega) other channels.2 ix marked

/-- `GateContract.marker_excludes_exec`, case: `routeEvidence`, the reporter continuation of the child over the suffix. -/
theorem GateContract.marker_excludes_exec.routeEvidence (b : BootInput) (tr : Trace) (i : Nat)
    (q : Attempt) (f : Frame) (bytes : ByteArray) (tid : Tid) (child : q.child = some tid)
    (byte : UInt8) (marker : q.marker = some (octets [byte]))
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s)
    (h : FromBoot installed b tr) (e : Emission installed tr i q f bytes) (last : KernelState)
    (w : Cursor) (bootLast : KernelState)
    (boot : Contracts.Attempt.BootPrefix installed tr.edges bootLast) (prior : List Edge)
    (fork : Edge) (suffix : List Edge) (c : Call) (status : PipeId) (j : Nat) (read : Edge)
    (reader : Call) (file : OpenFile) (cut : attemptEdges tr q = prior ++ fork :: suffix)
    (call : fork.call = some c) (who : c.tid = pid1) (forkNr : c.nr = 57)
    (childPid : c.result = some (Int.ofNat tid.val)) (lo : 1 < tid.val)
    (pipe : q.pipes[2]? = some status) (atRead : suffix[j]? = some read)
    (observed : read.call = some reader) (parent : reader.tid = pid1) (rd : reader.nr = 0)
    (capacity : reader.args.arg3 ≠ 0) (opened : read.callFile reader = some file)
    (target : file.target = OpenTarget.pipe status) (one : reader.result = some 1)
    (buffer : returnedBytes read reader reader.args.arg2 = some (octets [byte]))
    (priorWait : ∀ (x : Edge), x ∈ prior → ∀ (c : Call), x.call = some c → c.tid = pid1 → c.nr ≠ 61)
    (other : tid ≠ pid1) (n : Nat) (n_def : n = q.finishAt.getD tr.edges.length + 1)
    (base : List Edge) (base_def : base = List.take (q.beginAt + 1) (List.take n tr.edges))
    (inv : Invariant installed (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) last w)
    (hist : tr.edges = base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges))
    (invFull : Invariant installed tr.edges last w) (forkCursor : Cursor)
    (forkInv : Invariant installed (base ++ prior) fork.before forkCursor)
    (forkPrefix : List.take (base ++ prior).length (base ++ prior ++ fork :: (suffix ++ List.drop n tr.edges)) = base ++ prior)
    (forkBefore : Reached installed (base ++ prior) fork.before)
    (forkStep : Engine.step P fork.before fork.decision = Step.Result.next fork.after fork.events)
    (forkAfter : Reached installed (base ++ prior ++ [fork]) fork.after)
    (hvalid : (monAt installed tr.edges).valid = true)
    (hsq : ∀ (k : Nat), k < tr.edges.length → Launch.Send82Quiet (monAt installed (List.take k tr.edges)))
    (start : AttemptBeginNoChild base) (noFork : AttemptPriorForksFail prior)
    (empty : outstandingChild (base ++ prior) = none)
    (fresh : Llama2c.pipeBytes fork.after status = [])
    (peek : ∃ upto pipe, upto ≤ suffix.length ∧ (MarkerHistory.stateAt fork.after suffix upto).external.pipe? status = some pipe ∧ pipe.peek 1 = [byte])
    (writer : ∀ (i : Nat) (e : Edge), suffix[i]? = some e → ¬byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix i) status → byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix (i + 1)) status → preExecObservation tid status e = some PreExecOutcome.markerWritten)
    (reporter : ∀ (i : Nat) (e : Edge), suffix[i]? = some e → MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid ∨ executed e tid = true → MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix (i + 1)) tid)
    (beforeReporter : ∀ (i : Nat) (e : Edge), suffix[i]? = some e → preExecObservation tid status e = some PreExecOutcome.markerWritten → ¬MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid)
    (readStatus : MarkerHistory.StatusRead fork.after suffix tid status byte) :
    MarkerHistory.ReporterContinuation tid status suffix := by
  have noForks := (Launch.attempt_fork_window installed tr hvalid hsq e.index cut call who forkNr childPid
    (by omega)).2.2.2.1
  exact Sub.ChildExec.reporter_continuation (front := base ++ prior)
    (by simpa only [List.append_assoc] using inv) (fun inv => inv.sourceFacts.extra.childTrack)
    (fun inv => rmi inv.reached) other noForks beforeReporter

theorem GateContract.marker_excludes_exec (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {tid : Tid} (child : q.child = some tid) {byte : UInt8} (marker : q.marker = some (octets [byte]))
    (rmi : ∀ {h s}, Reached installed h s → MachineInv s) :
    ∀ edge ∈ attemptEdges tr q, executed edge tid = false := by
  obtain rfl := Option.some.inj (h.installed.symm.trans installed_eq)
  obtain ⟨last,w,inv⟩ := h.invariantZdr
  have reached : ∃ last, Contracts.Attempt.BootPrefix installed tr.edges last := by
    obtain ⟨s,ds,loaded,eq⟩ := h.execution
    exact ⟨_,b,s,ds,tr.edges.length,h.boot,loaded,by simp [eq],rfl⟩
  obtain ⟨bootLast,boot⟩ := reached
  obtain ⟨prior,fork,suffix,c,status,j,read,reader,file,cut,call,who,forkNr,childPid,lo,pipe,atRead,
      observed,parent,rd,capacity,opened,target,one,buffer,priorWait⟩ :=
    MarkerHistory.recorded_read_with_prior boot (fun edge mem => (inv.edges edge mem).permitted)
      GateContract.childOutcome e.index (by simp [e.emitted]) child marker
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  let n := (q.finishAt.getD tr.edges.length) + 1
  let base := (tr.edges.take n).take (q.beginAt+1)
  have hist : tr.edges = base ++ prior ++ (fork :: (suffix ++ tr.edges.drop n)) := by
    change attemptEdges tr q = prior ++ fork :: suffix at cut
    calc
      _ = (base ++ attemptEdges tr q) ++ tr.edges.drop n := by simp [base,attemptEdges,n]
      _ = _ := by simp [cut,List.append_assoc]
  have invFull : Invariant installed tr.edges last w := inv
  rw [hist] at inv
  obtain ⟨forkCursor, forkInv⟩ := inv.prefix (base ++ prior).length fork (by simp)
  have forkPrefix :
      (base ++ prior ++ (fork :: (suffix ++ tr.edges.drop n))).take (base ++ prior).length =
        base ++ prior := by
    change List.take (base ++ prior).length
      ((base ++ prior) ++ (fork :: (suffix ++ tr.edges.drop n))) = base ++ prior
    exact List.take_append_length
  rw [forkPrefix] at forkInv
  have forkBefore : Reached installed (base ++ prior) fork.before := by
    exact forkInv.reached
  have forkStep := reached_edge_step inv.reached (e := fork) (by simp)
  have forkAfter : Reached installed (base ++ prior ++ [fork]) fork.after := by
    simpa [List.append_assoc] using Reached.snoc forkBefore forkStep
  have hvalid : (monAt installed tr.edges).valid = true := invFull.endpoint.monitor
  have hsq : ∀ k < tr.edges.length, Launch.Send82Quiet (monAt installed (tr.edges.take k)) :=
    fun k hk => Launch.send82Quiet_of_invariant invFull k (Nat.le_of_lt hk)
  have start : AttemptBeginNoChild base :=
    Launch.attempt_begin_no_child installed tr hvalid hsq e.index (by
      change attemptEdges tr q ≠ []; rw [cut]; simp)
  have noFork : AttemptPriorForksFail prior :=
    (Launch.attempt_fork_window installed tr hvalid hsq e.index cut call who forkNr childPid (by omega)).1
  have empty := Facts.child_exec_lifetime forkBefore (rmi forkBefore) start noFork
  have fresh : Llama2c.pipeBytes fork.after status = [] := by
    exact GateContract.marker_excludes_exec.fresh b tr i q f bytes tid child byte marker rmi h e
      last w bootLast boot prior fork suffix c status j read reader file cut call who forkNr
      childPid lo pipe atRead observed parent rd capacity opened target one buffer priorWait other n
      rfl base rfl inv hist invFull forkCursor forkInv forkPrefix forkBefore forkStep forkAfter
      hvalid hsq start noFork empty
  have peek : ∃ upto pipe, upto ≤ suffix.length ∧
      (MarkerHistory.stateAt fork.after suffix upto).external.pipe? status = some pipe ∧
      pipe.peek 1 = [byte] := by
    exact GateContract.marker_excludes_exec.peek b tr i q f bytes tid child byte marker rmi h e last
      w bootLast boot prior fork suffix c status j read reader file cut call who forkNr childPid lo
      pipe atRead observed parent rd capacity opened target one buffer priorWait other n rfl base
      rfl inv hist invFull forkCursor forkInv forkPrefix forkBefore forkStep forkAfter hvalid hsq
      start noFork empty fresh
  have writer : ∀ i e, suffix[i]? = some e →
      byte ∉ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix i) status →
      byte ∈ Llama2c.pipeBytes (MarkerHistory.stateAt fork.after suffix (i + 1)) status →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten := by
    exact GateContract.marker_excludes_exec.writer b tr i q f bytes tid child byte marker rmi h e
      last w bootLast boot prior fork suffix c status j read reader file cut call who forkNr
      childPid lo pipe atRead observed parent rd capacity opened target one buffer priorWait other n
      rfl base rfl inv hist invFull forkCursor forkInv forkPrefix forkBefore forkStep forkAfter
      hvalid hsq start noFork empty fresh peek
  have reporter : ∀ i e, suffix[i]? = some e →
      (MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid ∨
        executed e tid = true) →
      MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix (i + 1)) tid := by
    exact GateContract.marker_excludes_exec.reporter b tr i q f bytes tid child byte marker rmi h e
      last w bootLast boot prior fork suffix c status j read reader file cut call who forkNr
      childPid lo pipe atRead observed parent rd capacity opened target one buffer priorWait other n
      rfl base rfl inv hist invFull forkCursor forkInv forkPrefix forkBefore forkStep forkAfter
      hvalid hsq start noFork empty fresh peek writer
  have beforeReporter : ∀ i e, suffix[i]? = some e →
      Contracts.Attempt.preExecObservation tid status e = some .markerWritten →
      ¬ MarkerHistory.outsideReporter (MarkerHistory.stateAt fork.after suffix i) tid := by
    exact GateContract.marker_excludes_exec.beforeReporter b tr i q f bytes tid child byte marker
      rmi h e last w bootLast boot prior fork suffix c status j read reader file cut call who forkNr
      childPid lo pipe atRead observed parent rd capacity opened target one buffer priorWait other n
      rfl base rfl inv hist invFull forkCursor forkInv forkPrefix forkBefore forkStep forkAfter
      hvalid hsq start noFork empty fresh peek writer reporter
  have readStatus := Facts.marker_status_components fresh peek writer reporter beforeReporter
  have routeEvidence : MarkerHistory.ReporterContinuation tid status suffix := by
    exact GateContract.marker_excludes_exec.routeEvidence b tr i q f bytes tid child byte marker rmi
      h e last w bootLast boot prior fork suffix c status j read reader file cut call who forkNr
      childPid lo pipe atRead observed parent rd capacity opened target one buffer priorWait other n
      rfl base rfl inv hist invFull forkCursor forkInv forkPrefix forkBefore forkStep forkAfter
      hvalid hsq start noFork empty fresh peek writer reporter beforeReporter readStatus
  have route := Facts.reporter_continuation routeEvidence
  exact MarkerHistory.attempt cut
    (MarkerHistory.pre_fork_no_exec inv other empty priorWait) call who other readStatus route

theorem GateContract.pre_exec_failure (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {tid : Tid} (child : q.child = some tid) {byte : UInt8} (marker : q.marker = some (octets [byte]))
    (rmi : ∀ {h s}, Reached installed h s → MachineInv s) :
    (∀ edge ∈ attemptEdges tr q, executed edge tid = false) ∧
      (attemptEdges tr q).any (fun edge => !(childExits tid edge).isEmpty) = true := by
  obtain ⟨st,waited,_⟩ := GateContract.wait_and_marker h e child
  have facts := h.childFacts e child
  obtain ⟨_,edge,status,index,_,exit,_⟩ := facts.reaped st waited
  rw [← Contracts.Attempt.childExits_eq] at exit
  refine ⟨GateContract.marker_excludes_exec h e child marker rmi, List.any_eq_true.mpr
    ⟨edge,List.mem_of_getElem? index,?_⟩⟩
  cases found : childExits tid edge with
  | nil => simp [found] at exit
  | cons => rfl

theorem GateContract.engine_collection (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {tid : Tid} (child : q.child = some tid) {st : UInt32} (waited : q.waited = some st)
    (eof : q.marker = some .empty) (survivedLoader : ¬LoaderDeathFor tr q) :
    ∃ run, Collected tr q run st := by
  have facts := h.childFacts e child
  obtain ⟨run, projection, childId, closed, release, killSleep, drained, marker, reaped, kill⟩ :=
    Contracts.Attempt.engine_collection_of e.index e.emitted child facts waited eof survivedLoader
  exact ⟨run, projection, childId, closed, release, killSleep, drained, marker, reaped, kill⟩

theorem GateContract.natural_wait (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {run : ChildRun} {st : UInt32} (col : Collected tr q run st) (survivedLoader : ¬LoaderDeathFor tr q)
    (natural : st.toNat % 128 ≠ Signal.SIGKILL) : run.jointStart.isSome = true ∧
    (if st.toNat % 128 = 0 then .exited (UInt8.ofNat (st.toNat / 256)).toNat ∈ run.steps.flatMap (childExits run.tid)
     else ∃ core, .killed (st.toNat % 128) core ∈ run.steps.flatMap (childExits run.tid)) := by
  have facts := h.childFacts e col.child
  exact Contracts.Attempt.natural_wait_of facts col.projection col.child rfl col.waited col.marker
    survivedLoader natural

theorem GateContract.deadline_kill (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {run : ChildRun} {st : UInt32} (col : Collected tr q run st)
    (killed : st.toNat % 128 = Signal.SIGKILL) : DeadlineKilled tr q run.tid := by
  have facts := h.childFacts e col.child
  obtain ⟨_, _, _, _, _, clean, _⟩ := Contracts.Attempt.collected_monitor e.index e.emitted col.child
  exact Contracts.Attempt.deadline_kill_of facts col.child col.killSleep clean col.waited killed

def jointOutput (run : ChildRun) : ByteArray :=
  match run.jointStart with
  | none => .empty
  | some joint => octets (Llama2c.pipeBytes ((run.steps.getLast?.map Edge.after).getD joint) run.sink)

theorem Engine.launchOk : Llama2c.DeployLaunchOk gateElf engineElf := Llama2c.Deploy.Admitted.deployment_ok

structure LaunchInputs (b : BootInput) (a : Inputs) (tid : Tid) : Prop where
  header : a.weights.toList = Llama2c.ckptBytes (a.weights.toList.drop Llama2c.hdrLen)
  body : Llama2c.BodyOk (a.weights.toList.drop Llama2c.hdrLen)
  sys : Llama2c.promptOk (promptField a.req 0).toList
  user : Llama2c.promptOk (promptField a.req 512).toList
  complete : b.limits.isComplete = true
  cpu : Llama2c.CpuUnlimited b.limits
  child : 1 < tid.val
  pidMax : tid.val < pidMaxLimit
  minor : 255 < b.minor ∧ b.minor < 2^20

theorem launch_inputs_of_pid_bounds {a : Inputs} {rx : Received} {tid : Tid}
    (boot : BootOk installed gateElf b) (weights : weightsOf rx = some (a.weights, a.reqs))
    (lower : 1 < tid.val) (upper : tid.val < pidMaxLimit) : LaunchInputs b a tid := by
  obtain ⟨header, body⟩ := launch_weights weights
  obtain ⟨complete, minor⟩ := boot_resources boot
  exact ⟨header, body, launch_prompt_field a.req 0, launch_prompt_field a.req 512,
    complete, LinuxLemmas.bootOk_installed_cpuUnlimited boot, lower, upper, minor⟩

theorem GateContract.launch_inputs (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {a : Inputs} (auth : Authenticated (received model tr) i a) {run : ChildRun} {st : UInt32}
    (col : Collected tr q run st) : LaunchInputs b a run.tid := by
  obtain ⟨lower, upper, _⟩ := (attempt_processes h e).child run.tid col.child
  have ident := Option.some.inj (h.installed.symm.trans installed_eq)
  exact launch_inputs_of_pid_bounds (ident ▸ h.boot) auth.weights lower upper

/-- The remaining launch-site facts concern the loader image, its authenticated file pages
and the pipe setup actually inherited by this child. -/
structure JointExecSetup (b : BootInput) (a : Inputs) (run : ChildRun) (joint start loaded : KernelState) : Prop where
  projected : projectStart joint run.tid run.source run.sink = some start
  loadedFrom : Llama2c.LaunchFor engineElf loaded run.tid
    (Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (a.weights.toList.drop Llama2c.hdrLen))
      (promptField a.req 0).toList (promptField a.req 512).toList linuxNrOpen)
    b.limits (a.weights.toList.drop Llama2c.hdrLen) (promptField a.req 0).toList (promptField a.req 512).toList soloPorts
  view : LaunchView joint loaded run.tid
  fileLayout : ExecFileLayout joint run.tid (a.weights.toList.drop Llama2c.hdrLen)
  capacity : ∀ t table, joint.external.task? run.tid = some t →
    joint.external.fileTable? t.fileTable = some table → min Llama2c.nofileLimit table.minCapacity = Llama2c.nofileLimit
  stdinFd : descriptorFile? joint run.tid 0 = some (Llama2c.pipeFile run.source 0)
  stdoutFd : descriptorFile? joint run.tid 1 = some (Llama2c.pipeFile run.sink 1)
  writers : joint.external.pipeHasWriter run.source = false ∧ start.external.pipeHasWriter run.source = false
  reader : start.external.pipeHasReader run.sink = true
  input : Llama2c.pipeBytes joint run.source = (lines a.req).toList
  output : Llama2c.pipeBytes joint run.sink = []

theorem joint_exec_of_install {b : BootInput} {a : Inputs} {run : ChildRun} {exec : Edge}
    (args : LaunchInputs b a run.tid) (current : exec.after.external.current = some run.tid)
    (stdio : ExecStdio exec) (hit : executed exec run.tid = true)
    {ch prior t proc} (elf : InstalledEngine exec.after run.tid
      (Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (a.weights.toList.drop Llama2c.hdrLen))
        (promptField a.req 0).toList (promptField a.req 512).toList) ch prior t proc)
    (files : ExecFileLayout exec.after run.tid (a.weights.toList.drop Llama2c.hdrLen))
    (pipes : ExecPipes a run exec.after) : ∃ start loaded, JointExecSetup b a run exec.after start loaded := by
  obtain ⟨w, reference⟩ := Engine.launchOk b.limits b.minor _ _ _ run.tid args.complete args.cpu args.body args.sys args.user
    args.child args.pidMax args.minor.1 args.minor.2
  obtain ⟨loaded,launch,view⟩ := elf.launch reference
  obtain ⟨start,projected⟩ := project_at_exec (source := run.source) current view files stdio hit pipes.reader
  obtain ⟨writers,reader⟩ := project_exec_pipe_ends projected
  obtain ⟨fin,fout,src,sink,fd0,fd1,_,finPipe,foutPipe,_⟩ := exec_stdio_files stdio hit
  rw [pipes.descriptions 0 fin src (by decide) fd0 finPipe] at fd0
  rw [pipes.descriptions 1 fout sink (by decide) fd1 foutPipe] at fd1
  exact ⟨start,loaded,projected,launch,view,files,fun _ table _ _ => exec_fd_capacity table,
    fd0,fd1,⟨pipes.closed,writers.trans pipes.closed⟩,reader,pipes.input,pipes.output⟩

private theorem prefix_through {edges s w j exec} (inv : Invariant installed edges s w)
    (pos : edges[j]? = some exec) :
    Reached installed (edges.take j ++ [exec]) exec.after ∧
      ∀ e ∈ edges.take j ++ [exec], OnlyModelFile e := by
  have member := List.mem_of_getElem? pos
  obtain ⟨_,before⟩ := inv.prefix j exec pos
  constructor
  · cases exec
    exact .snoc before.reached (reached_edge_step inv.reached member)
  · intro e present
    apply (inv.edges e _).files
    rcases List.mem_append.mp present with prior | last
    · exact List.mem_of_mem_take prior
    · simpa only [List.mem_singleton.mp last] using member

theorem metadata_edge_before_exec_proved : ∀ {pre : List Edge} {exec : Edge} {tid : Tid}
    (reach : Reached installed (pre ++ [exec]) exec.after) (selected : SelectedExec pre exec tid)
    (rmi : ∀ {h s}, Reached installed h s → MachineInv s)
    {e : Edge} (mem : e ∈ pre ++ [exec]), LaunchMetadataEdge e :=
  Files.metadata_edge_of_preserves (fun b s ok loaded => by
    obtain ⟨pc, fds⟩ := GateContract.bootEntry ok loaded
    exact empty_invariant ok loaded pc fds (Control.boot loaded)
      (Cleanup.boot_pid1_signals_quiet loaded) (boot_pid1_process loaded)
      (boot_noKvm loaded) (boot_low_pages ok loaded)) (joint_step_of_cases gateCase_zdr)

/-- `GateContract.exec_launch_state`, case: `cwdEvidence`, the launched task's working directory is the root after the exec. -/
theorem GateContract.exec_launch_state.cwdEvidence (model : Model) (b : BootInput) (tr : Trace)
    (i : Nat) (q : Attempt) (f : Frame) (bytes : ByteArray) (h : FromBoot model b tr)
    (e : Emission model tr i q f bytes) (a : Inputs) (auth : Authenticated (received model tr) i a)
    (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s) (exec : Edge)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true) (actual : run.jointStart = some exec.after)
    (last : KernelState) (cursor : Cursor) (inv : Invariant installed tr.edges last cursor)
    (mem : exec ∈ tr.edges) (stdio : ExecStdio exec)
    (step : Engine.step P exec.before exec.decision = Step.Result.next exec.after exec.events)
    (reached : Reached installed (List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec]) exec.after)
    (files : ∀ (e : Edge), e ∈ List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec] → OnlyModelFile e)
    (args : LaunchInputs b a run.tid) (ident : model = installed)
    (selected : SelectedExec (List.take (projectionExecIndex tr q run.tid) tr.edges) exec run.tid)
    (modelFields : Files.modelFeatures exec.after.external) (l : Loader.Launch)
    (l_def : l = Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (List.drop Llama2c.hdrLen a.weights.toList)) (promptField a.req 0).toList (promptField a.req 512).toList)
    (sourceCursor : Cursor)
    (sourceInv : Invariant installed (List.take (projectionExecIndex tr q run.tid) tr.edges) exec.before sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (filter : ∀ (c : exec.before.external.PendingSyscall run.tid), exec.before.external.pendingSyscall? run.tid = some c → Engine.seccompVerdict exec.before.external c = Seccomp.Verdict.allow) :
    ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0 :=
  Extra.ChildTrack.exec_rootCwd sourceInv sourceMachine sourceInv.sourceFacts.extra.childTrack rfl step hit
    Sub.ChildExec.exec_caller_fs

/-- Inode 7 is present after some edge before the selected exec. The emitted attempt begins
after PID 1's creating open (`Files.created_of_attempt`: before that open the monitor keeps a
pre-create state with no attempt), and that open installed inode 7 (`Files.good_present`). -/
theorem GateContract.exec_launch_state.modelCreated (model : Model) (b : BootInput) (tr : Trace)
    (i : Nat) (q : Attempt) (f : Frame) (bytes : ByteArray) (h : FromBoot model b tr)
    (e : Emission model tr i q f bytes) (a : Inputs) (auth : Authenticated (received model tr) i a)
    (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s) (exec : Edge)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true) (actual : run.jointStart = some exec.after)
    (last : KernelState) (cursor : Cursor) (inv : Invariant installed tr.edges last cursor)
    (mem : exec ∈ tr.edges) (stdio : ExecStdio exec)
    (step : Engine.step P exec.before exec.decision = Step.Result.next exec.after exec.events)
    (reached : Reached installed (List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec]) exec.after)
    (files : ∀ (e : Edge), e ∈ List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec] → OnlyModelFile e)
    (args : LaunchInputs b a run.tid) (ident : model = installed)
    (selected : SelectedExec (List.take (projectionExecIndex tr q run.tid) tr.edges) exec run.tid)
    (modelFields : Files.modelFeatures exec.after.external) (l : Loader.Launch)
    (l_def : l = Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (List.drop Llama2c.hdrLen a.weights.toList)) (promptField a.req 0).toList (promptField a.req 512).toList)
    (sourceCursor : Cursor)
    (sourceInv : Invariant installed (List.take (projectionExecIndex tr q run.tid) tr.edges) exec.before sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (filter : ∀ (c : exec.before.external.PendingSyscall run.tid), exec.before.external.pendingSyscall? run.tid = some c → Engine.seccompVerdict exec.before.external c = Seccomp.Verdict.allow)
    (cwdEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0) :
    ∃ e ∈ List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec],
      Files.modelPresent e.after.external := by
  subst ident
  obtain ⟨j, x, lt, pos, good⟩ := Files.created_of_attempt inv.endpoint.monitor e.index
  refine ⟨x, List.mem_append_left _ ?_, Files.good_present inv pos good⟩
  have bound : j < projectionExecIndex tr q run.tid := by dsimp only [projectionExecIndex]; omega
  exact List.mem_of_getElem? (l := List.take _ tr.edges) (i := j) (by
    rw [List.getElem?_take, if_pos bound]; exact pos)

/-- `GateContract.exec_launch_state`, case: `createdEvidence`, inode 7 is the tmpfs model file with
the LFS size limit after the exec: present after the creating open (`modelCreated`), kept up to the
exec, with the writer metadata of the target `MachineInv`. -/
theorem GateContract.exec_launch_state.createdEvidence (model : Model) (b : BootInput) (tr : Trace)
    (i : Nat) (q : Attempt) (f : Frame) (bytes : ByteArray) (h : FromBoot model b tr)
    (e : Emission model tr i q f bytes) (a : Inputs) (auth : Authenticated (received model tr) i a)
    (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s) (exec : Edge)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true) (actual : run.jointStart = some exec.after)
    (last : KernelState) (cursor : Cursor) (inv : Invariant installed tr.edges last cursor)
    (mem : exec ∈ tr.edges) (stdio : ExecStdio exec)
    (step : Engine.step P exec.before exec.decision = Step.Result.next exec.after exec.events)
    (reached : Reached installed (List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec]) exec.after)
    (files : ∀ (e : Edge), e ∈ List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec] → OnlyModelFile e)
    (args : LaunchInputs b a run.tid) (ident : model = installed)
    (selected : SelectedExec (List.take (projectionExecIndex tr q run.tid) tr.edges) exec run.tid)
    (modelFields : Files.modelFeatures exec.after.external) (l : Loader.Launch)
    (l_def : l = Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (List.drop Llama2c.hdrLen a.weights.toList)) (promptField a.req 0).toList (promptField a.req 512).toList)
    (sourceCursor : Cursor)
    (sourceInv : Invariant installed (List.take (projectionExecIndex tr q run.tid) tr.edges) exec.before sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (filter : ∀ (c : exec.before.external.PendingSyscall run.tid), exec.before.external.pendingSyscall? run.tid = some c → Engine.seccompVerdict exec.before.external c = Seccomp.Verdict.allow)
    (cwdEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0) :
    ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧ md.fileSystemType = some FileSystemType.tmpfs ∧ md.maxBytes = Recorded.known (MaxBytesBounds.exact Llama2c.maxLfsFileSize) := by
  have present := Files.present_history reached
    (fun _ mem => metadata_edge_before_exec_proved reached selected rmi mem)
    (GateContract.exec_launch_state.modelCreated model b tr i q f bytes h e a auth run st col rmi exec
      index hit actual last cursor inv mem stdio step reached files args ident selected modelFields
      l l_def sourceCursor sourceInv sourceMachine filter cwdEvidence)
  obtain ⟨md, found⟩ := Option.isSome_iff_exists.mp present
  have writer := (rmi reached).file7.metadata md found
  exact ⟨md, found, writer.tmpfs, writer.maximum⟩

/-- `dataEvidence` from the four facts named in `Files/ModelData.lean`: the kernel write facts
(`Files.ModelWriteAppends`, `Files.ModelWriteQuiet`), the kernel open fact
(`Files.ModelOpenQuiet`) and the parse link (`Files.WrittenWeights`). Inode 7 holds the bytes the
monitor accounts for in every tracked phase (`Files.stored_held`), the session is serving at the
selected exec (`Files.exec_serving`), and there the accounted bytes are the session's
`writeModel` chunks. -/
theorem GateContract.exec_launch_state.dataEvidence_of
    (write : Files.ModelWriteAppends) (quietWrite : Files.ModelWriteQuiet)
    (quietOpen : Files.ModelOpenQuiet) (parse : Files.WrittenWeights tr)
    (e : Emission installed tr i q f bytes) {a : Inputs}
    (auth : Authenticated (received installed tr) i a) {run : ChildRun} {st : UInt32}
    (col : Collected tr q run st)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s) {exec : Edge}
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true) (actual : run.jointStart = some exec.after)
    {last : KernelState} {cursor : Cursor} (inv : Invariant installed tr.edges last cursor) :
    Files.FileData exec.after 7 a.weights.toList :=
  Files.data_at_exec write quietWrite quietOpen parse inv e.index (by rw [e.emitted]; rfl) index hit
    (Files.exec_inside col.projection actual) (Files.child_not_pid1 inv rmi e.index col.child)
    auth.weights

/-- `GateContract.exec_launch_state`, case: `dataEvidence`, inode 7 holds exactly the received weights after the exec. -/
theorem GateContract.exec_launch_state.dataEvidence (model : Model) (b : BootInput) (tr : Trace)
    (i : Nat) (q : Attempt) (f : Frame) (bytes : ByteArray) (h : FromBoot model b tr)
    (e : Emission model tr i q f bytes) (a : Inputs) (auth : Authenticated (received model tr) i a)
    (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s) (exec : Edge)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true) (actual : run.jointStart = some exec.after)
    (last : KernelState) (cursor : Cursor) (inv : Invariant installed tr.edges last cursor)
    (mem : exec ∈ tr.edges) (stdio : ExecStdio exec)
    (step : Engine.step P exec.before exec.decision = Step.Result.next exec.after exec.events)
    (reached : Reached installed (List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec]) exec.after)
    (files : ∀ (e : Edge), e ∈ List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec] → OnlyModelFile e)
    (args : LaunchInputs b a run.tid) (ident : model = installed)
    (selected : SelectedExec (List.take (projectionExecIndex tr q run.tid) tr.edges) exec run.tid)
    (modelFields : Files.modelFeatures exec.after.external) (l : Loader.Launch)
    (l_def : l = Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (List.drop Llama2c.hdrLen a.weights.toList)) (promptField a.req 0).toList (promptField a.req 512).toList)
    (sourceCursor : Cursor)
    (sourceInv : Invariant installed (List.take (projectionExecIndex tr q run.tid) tr.edges) exec.before sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (filter : ∀ (c : exec.before.external.PendingSyscall run.tid), exec.before.external.pendingSyscall? run.tid = some c → Engine.seccompVerdict exec.before.external c = Seccomp.Verdict.allow)
    (cwdEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (createdEvidence : ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧ md.fileSystemType = some FileSystemType.tmpfs ∧ md.maxBytes = Recorded.known (MaxBytesBounds.exact Llama2c.maxLfsFileSize)) :
    ∃ pages, exec.after.external.fileSystem.contents.get? 7 = some (FileContents.known a.weights.toList.length pages) ∧ (∀ (i : Nat), i < BackingStore.pageCount a.weights.toList.length → (pages.get? i).isSome = true) ∧ (FileContents.known a.weights.toList.length pages).read exec.after.external.backing 0 a.weights.toList.length = some a.weights.toList := by
  subst ident
  exact GateContract.exec_launch_state.dataEvidence_of Files.model_write_appends
    Files.model_write_quiet Files.model_open_quiet
    (Files.written_weights_of (GateContract.load_key_link h e)) e auth col rmi index hit actual inv

/-- `GateContract.exec_launch_state`, case: `imageEvidence`, the exec handler commits the deployment image. -/
theorem GateContract.exec_launch_state.imageEvidence (model : Model) (b : BootInput) (tr : Trace)
    (i : Nat) (q : Attempt) (f : Frame) (bytes : ByteArray) (h : FromBoot model b tr)
    (e : Emission model tr i q f bytes) (a : Inputs) (auth : Authenticated (received model tr) i a)
    (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s) (exec : Edge)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true) (actual : run.jointStart = some exec.after)
    (last : KernelState) (cursor : Cursor) (inv : Invariant installed tr.edges last cursor)
    (mem : exec ∈ tr.edges) (stdio : ExecStdio exec)
    (step : Engine.step P exec.before exec.decision = Step.Result.next exec.after exec.events)
    (reached : Reached installed (List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec]) exec.after)
    (files : ∀ (e : Edge), e ∈ List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec] → OnlyModelFile e)
    (args : LaunchInputs b a run.tid) (ident : model = installed)
    (selected : SelectedExec (List.take (projectionExecIndex tr q run.tid) tr.edges) exec run.tid)
    (modelFields : Files.modelFeatures exec.after.external) (l : Loader.Launch)
    (l_def : l = Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (List.drop Llama2c.hdrLen a.weights.toList)) (promptField a.req 0).toList (promptField a.req 512).toList)
    (sourceCursor : Cursor)
    (sourceInv : Invariant installed (List.take (projectionExecIndex tr q run.tid) tr.edges) exec.before sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (filter : ∀ (c : exec.before.external.PendingSyscall run.tid), exec.before.external.pendingSyscall? run.tid = some c → Engine.seccompVerdict exec.before.external c = Seccomp.Verdict.allow)
    (cwdEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (createdEvidence : ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧ md.fileSystemType = some FileSystemType.tmpfs ∧ md.maxBytes = Recorded.known (MaxBytesBounds.exact Llama2c.maxLfsFileSize))
    (dataEvidence : ∃ pages, exec.after.external.fileSystem.contents.get? 7 = some (FileContents.known a.weights.toList.length pages) ∧ (∀ (i : Nat), i < BackingStore.pageCount a.weights.toList.length → (pages.get? i).isSome = true) ∧ (FileContents.known a.weights.toList.length pages).read exec.after.external.backing 0 a.weights.toList.length = some a.weights.toList)
    (cwd : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (created : ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧ md.fileSystemType = some FileSystemType.tmpfs ∧ md.maxBytes = Recorded.known (MaxBytesBounds.exact Llama2c.maxLfsFileSize))
    (pages : Std.TreeMap Nat BackingStore.PageId compare)
    (atFile : exec.after.external.fileSystem.contents.get? 7 = some (FileContents.known a.weights.toList.length pages))
    (dense : ∀ (i : Nat), i < BackingStore.pageCount a.weights.toList.length → (pages.get? i).isSome = true)
    (bytesAt : (FileContents.known a.weights.toList.length pages).read exec.after.external.backing 0 a.weights.toList.length = some a.weights.toList)
    (checkpoint : Files.FileData exec.after 7 a.weights.toList)
    (checkpoint_def : checkpoint = Exists.intro pages ⟨atFile, ⟨dense, bytesAt⟩⟩)
    (r : Syscalls.Result) (handler : ExecHandler exec run.tid r)
    (returned : Engine.completeSyscall P exec.before run.tid r = Step.Result.next exec.after exec.events) :
    ∃ ch prior t proc, CommittedImage r run.tid l ch prior t proc := by
  subst model
  obtain ⟨initial,ds,boot,traceEq⟩ := h.execution
  have origin : Extra.EngineReplay.Origin tr.edges last b := by
    subst tr
    exact Extra.EngineReplay.origin_of_trace last h.boot boot col.projection actual
  obtain ⟨drops,limits⟩ := Sub.ChildExec.ordered_of_executed sourceInv hit
  exact Sub.ChildExec.committedImage_at_projection inv origin e.index col.projection actual index
    sourceInv hit handler l_def (fun call _ => l_def ▸ Sub.ChildExec.execCredentials_of_sites sourceInv hit
      (Sub.ChildExec.dropSites_of_order sourceInv drops) call _ _ _ _) limits

/-- `GateContract.exec_launch_state`, case: `cwdAfterEvidence`, the working directory is the root after the exec (second use). -/
theorem GateContract.exec_launch_state.cwdAfterEvidence (model : Model) (b : BootInput) (tr : Trace)
    (i : Nat) (q : Attempt) (f : Frame) (bytes : ByteArray) (h : FromBoot model b tr)
    (e : Emission model tr i q f bytes) (a : Inputs) (auth : Authenticated (received model tr) i a)
    (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s) (exec : Edge)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true) (actual : run.jointStart = some exec.after)
    (last : KernelState) (cursor : Cursor) (inv : Invariant installed tr.edges last cursor)
    (mem : exec ∈ tr.edges) (stdio : ExecStdio exec)
    (step : Engine.step P exec.before exec.decision = Step.Result.next exec.after exec.events)
    (reached : Reached installed (List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec]) exec.after)
    (files : ∀ (e : Edge), e ∈ List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec] → OnlyModelFile e)
    (args : LaunchInputs b a run.tid) (ident : model = installed)
    (selected : SelectedExec (List.take (projectionExecIndex tr q run.tid) tr.edges) exec run.tid)
    (modelFields : Files.modelFeatures exec.after.external) (l : Loader.Launch)
    (l_def : l = Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (List.drop Llama2c.hdrLen a.weights.toList)) (promptField a.req 0).toList (promptField a.req 512).toList)
    (sourceCursor : Cursor)
    (sourceInv : Invariant installed (List.take (projectionExecIndex tr q run.tid) tr.edges) exec.before sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (filter : ∀ (c : exec.before.external.PendingSyscall run.tid), exec.before.external.pendingSyscall? run.tid = some c → Engine.seccompVerdict exec.before.external c = Seccomp.Verdict.allow)
    (cwdEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (createdEvidence : ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧ md.fileSystemType = some FileSystemType.tmpfs ∧ md.maxBytes = Recorded.known (MaxBytesBounds.exact Llama2c.maxLfsFileSize))
    (dataEvidence : ∃ pages, exec.after.external.fileSystem.contents.get? 7 = some (FileContents.known a.weights.toList.length pages) ∧ (∀ (i : Nat), i < BackingStore.pageCount a.weights.toList.length → (pages.get? i).isSome = true) ∧ (FileContents.known a.weights.toList.length pages).read exec.after.external.backing 0 a.weights.toList.length = some a.weights.toList)
    (cwd : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (created : ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧ md.fileSystemType = some FileSystemType.tmpfs ∧ md.maxBytes = Recorded.known (MaxBytesBounds.exact Llama2c.maxLfsFileSize))
    (pages : Std.TreeMap Nat BackingStore.PageId compare)
    (atFile : exec.after.external.fileSystem.contents.get? 7 = some (FileContents.known a.weights.toList.length pages))
    (dense : ∀ (i : Nat), i < BackingStore.pageCount a.weights.toList.length → (pages.get? i).isSome = true)
    (bytesAt : (FileContents.known a.weights.toList.length pages).read exec.after.external.backing 0 a.weights.toList.length = some a.weights.toList)
    (checkpoint : Files.FileData exec.after 7 a.weights.toList)
    (checkpoint_def : checkpoint = Exists.intro pages ⟨atFile, ⟨dense, bytesAt⟩⟩)
    (r : Syscalls.Result) (handler : ExecHandler exec run.tid r)
    (returned : Engine.completeSyscall P exec.before run.tid r = Step.Result.next exec.after exec.events)
    (imageEvidence : ∃ ch prior t proc, CommittedImage r run.tid l ch prior t proc) :
    ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0 := by
  exact cwdEvidence

/-- `GateContract.exec_launch_state`, case: `pipeEvidence`, the exec's stdio pipes carry the run's input and output. -/
theorem GateContract.exec_launch_state.pipeEvidence (model : Model) (b : BootInput) (tr : Trace)
    (i : Nat) (q : Attempt) (f : Frame) (bytes : ByteArray) (h : FromBoot model b tr)
    (e : Emission model tr i q f bytes) (a : Inputs) (auth : Authenticated (received model tr) i a)
    (run : ChildRun) (st : UInt32) (col : Collected tr q run st)
    (rmi : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s) (exec : Edge)
    (index : tr.edges[projectionExecIndex tr q run.tid]? = some exec)
    (hit : executed exec run.tid = true) (actual : run.jointStart = some exec.after)
    (last : KernelState) (cursor : Cursor) (inv : Invariant installed tr.edges last cursor)
    (mem : exec ∈ tr.edges) (stdio : ExecStdio exec)
    (step : Engine.step P exec.before exec.decision = Step.Result.next exec.after exec.events)
    (reached : Reached installed (List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec]) exec.after)
    (files : ∀ (e : Edge), e ∈ List.take (projectionExecIndex tr q run.tid) tr.edges ++ [exec] → OnlyModelFile e)
    (args : LaunchInputs b a run.tid) (ident : model = installed)
    (selected : SelectedExec (List.take (projectionExecIndex tr q run.tid) tr.edges) exec run.tid)
    (modelFields : Files.modelFeatures exec.after.external) (l : Loader.Launch)
    (l_def : l = Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (List.drop Llama2c.hdrLen a.weights.toList)) (promptField a.req 0).toList (promptField a.req 512).toList)
    (sourceCursor : Cursor)
    (sourceInv : Invariant installed (List.take (projectionExecIndex tr q run.tid) tr.edges) exec.before sourceCursor)
    (sourceMachine : MachineInv exec.before)
    (filter : ∀ (c : exec.before.external.PendingSyscall run.tid), exec.before.external.pendingSyscall? run.tid = some c → Engine.seccompVerdict exec.before.external c = Seccomp.Verdict.allow)
    (cwdEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (createdEvidence : ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧ md.fileSystemType = some FileSystemType.tmpfs ∧ md.maxBytes = Recorded.known (MaxBytesBounds.exact Llama2c.maxLfsFileSize))
    (dataEvidence : ∃ pages, exec.after.external.fileSystem.contents.get? 7 = some (FileContents.known a.weights.toList.length pages) ∧ (∀ (i : Nat), i < BackingStore.pageCount a.weights.toList.length → (pages.get? i).isSome = true) ∧ (FileContents.known a.weights.toList.length pages).read exec.after.external.backing 0 a.weights.toList.length = some a.weights.toList)
    (cwd : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0)
    (created : ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧ md.fileSystemType = some FileSystemType.tmpfs ∧ md.maxBytes = Recorded.known (MaxBytesBounds.exact Llama2c.maxLfsFileSize))
    (pages : Std.TreeMap Nat BackingStore.PageId compare)
    (atFile : exec.after.external.fileSystem.contents.get? 7 = some (FileContents.known a.weights.toList.length pages))
    (dense : ∀ (i : Nat), i < BackingStore.pageCount a.weights.toList.length → (pages.get? i).isSome = true)
    (bytesAt : (FileContents.known a.weights.toList.length pages).read exec.after.external.backing 0 a.weights.toList.length = some a.weights.toList)
    (checkpoint : Files.FileData exec.after 7 a.weights.toList)
    (checkpoint_def : checkpoint = Exists.intro pages ⟨atFile, ⟨dense, bytesAt⟩⟩)
    (r : Syscalls.Result) (handler : ExecHandler exec run.tid r)
    (returned : Engine.completeSyscall P exec.before run.tid r = Step.Result.next exec.after exec.events)
    (imageEvidence : ∃ ch prior t proc, CommittedImage r run.tid l ch prior t proc)
    (cwdAfterEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧ exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0) :
    ExecPipeEvidence a run exec.after := by
  subst model
  apply Sub.ChildExec.Pipes.pipeEvidence_from_fds _ inv e.index col.projection actual index hit step
    sourceInv sourceMachine (GateContract.load_key_link h e) auth.load auth.weights auth.request imageEvidence returned
  intro past state cursor decision target events prior machine accepted kind skipped
  exact KernelFrame.pid1Fds_frame_at prior machine
    (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior prior.sourceFacts.prefixMachine) accepted kind skipped

theorem GateContract.exec_launch_state (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {a : Inputs} (auth : Authenticated (received model tr) i a) {run : ChildRun} {st : UInt32}
    (col : Collected tr q run st) {joint} (actual : run.jointStart = some joint)
    (rmi : ∀ {h s}, Reached installed h s → MachineInv s) :
    ∃ start loaded, JointExecSetup b a run joint start loaded := by
  obtain ⟨exec,index,hit,rfl⟩ := exec_of_projection col.projection actual
  obtain ⟨last,cursor,inv⟩ := h.invariantZdr
  have mem := List.mem_of_getElem? index
  have stdio := (inv.edges exec mem).exec
  have step := reached_edge_step inv.reached mem
  obtain ⟨reached,files⟩ := prefix_through inv index
  have args := GateContract.launch_inputs h e auth col
  have ident := Option.some.inj (h.installed.symm.trans installed_eq)
  have selected : SelectedExec (tr.edges.take (projectionExecIndex tr q run.tid)) exec run.tid :=
    ⟨⟨tr,q,run,i,ident ▸ e.index,col.projection,rfl,actual,rfl,index⟩,hit⟩
  have modelFields := Files.model_features_history reached fun _ mem =>
    metadata_edge_before_exec_proved reached selected rmi mem
  let l := Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (a.weights.toList.drop Llama2c.hdrLen))
    (promptField a.req 0).toList (promptField a.req 512).toList
  obtain ⟨sourceCursor, sourceInv⟩ := inv.prefix (projectionExecIndex tr q run.tid) exec index
  have sourceMachine := rmi sourceInv.reached
  have filter (c : KernelData.PendingSyscall exec.before.external run.tid)
      (_ : exec.before.external.pendingSyscall? run.tid = some c) :
      Engine.seccompVerdict exec.before.external c = .allow :=
    Fields.Seccomp.pending_allowed sourceMachine.seccomp c
  have cwdEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧
      exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0 := by
    exact GateContract.exec_launch_state.cwdEvidence model b tr i q f bytes h e a auth run st col
      rmi exec index hit actual last cursor inv mem stdio step reached files args ident selected
      modelFields l rfl sourceCursor sourceInv sourceMachine filter
  have createdEvidence : ∃ md, exec.after.external.fileSystem.metadata.get? 7 = some md ∧
      md.fileSystemType = some .tmpfs ∧ md.maxBytes = .known (.exact Llama2c.maxLfsFileSize) := by
    exact GateContract.exec_launch_state.createdEvidence model b tr i q f bytes h e a auth run st
      col rmi exec index hit actual last cursor inv mem stdio step reached files args ident selected
      modelFields l rfl sourceCursor sourceInv sourceMachine filter cwdEvidence
  have dataEvidence : ∃ pages, exec.after.external.fileSystem.contents.get? 7 = some (.known a.weights.toList.length pages) ∧
      (∀ i < BackingStore.pageCount a.weights.toList.length, (pages.get? i).isSome = true) ∧
      FileContents.read (.known a.weights.toList.length pages) exec.after.external.backing 0 a.weights.toList.length = some a.weights.toList := by
    exact GateContract.exec_launch_state.dataEvidence model b tr i q f bytes h e a auth run st col
      rmi exec index hit actual last cursor inv mem stdio step reached files args ident selected
      modelFields l rfl sourceCursor sourceInv sourceMachine filter cwdEvidence createdEvidence
  obtain ⟨cwd,created,data⟩ := Facts.checkpoint_file_data reached (rmi reached) run.tid a.weights.toList
    cwdEvidence createdEvidence dataEvidence
  obtain ⟨pages,atFile,dense,bytesAt⟩ := data
  let checkpoint : Files.FileData exec.after 7 a.weights.toList :=
    ⟨pages,atFile,dense,bytesAt⟩
  obtain ⟨r,handler,returned⟩ := exec_handler_of_edge hit step filter
  have imageEvidence : ∃ ch prior t proc, CommittedImage r run.tid l ch prior t proc := by
    exact GateContract.exec_launch_state.imageEvidence model b tr i q f bytes h e a auth run st col
      rmi exec index hit actual last cursor inv mem stdio step reached files args ident selected
      modelFields l rfl sourceCursor sourceInv sourceMachine filter cwdEvidence createdEvidence
      dataEvidence cwd created pages atFile dense bytesAt checkpoint rfl r handler returned
  have cwdAfterEvidence : ∃ t fs, exec.after.external.task? run.tid = some t ∧
      exec.after.external.fsContext? t.fsContext = some fs ∧ fs.currentDirectory = 0 := by
    exact GateContract.exec_launch_state.cwdAfterEvidence model b tr i q f bytes h e a auth run st
      col rmi exec index hit actual last cursor inv mem stdio step reached files args ident selected
      modelFields l rfl sourceCursor sourceInv sourceMachine filter cwdEvidence createdEvidence
      dataEvidence cwd created pages atFile dense bytesAt checkpoint rfl r handler returned
      imageEvidence
  have pipeEvidence : ExecPipeEvidence a run exec.after := by
    exact GateContract.exec_launch_state.pipeEvidence model b tr i q f bytes h e a auth run st col
      rmi exec index hit actual last cursor inv mem stdio step reached files args ident selected
      modelFields l rfl sourceCursor sourceInv sourceMachine filter cwdEvidence createdEvidence
      dataEvidence cwd created pages atFile dense bytesAt checkpoint rfl r handler returned
      imageEvidence cwdAfterEvidence
  obtain ⟨image,cwd',evidence⟩ := Facts.committed_image (e := exec) (tid := run.tid)
    (a := a) (run := run) rfl stdio sourceMachine handler returned imageEvidence cwdAfterEvidence pipeEvidence
  obtain ⟨ch,prior,t,proc,image⟩ := image
  have pipes := Facts.exec_pipes (e := exec) (a := a) (run := run)
    (rmi reached) stdio hit evidence
  obtain ⟨current,elf⟩ := installedEngine_of_return image returned
  rw [args.header] at checkpoint
  obtain ⟨md,atModel,tmpfs,limit⟩ := created
  exact joint_exec_of_install args current stdio hit elf
    (Files.exec_file_layout reached files cwd ⟨md,atModel,tmpfs,(modelFields md atModel).2,limit⟩ checkpoint) pipes

theorem GateContract.exec_launch (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {a : Inputs} (auth : Authenticated (received model tr) i a) {run : ChildRun} {st : UInt32}
    (col : Collected tr q run st) (started : run.jointStart.isSome = true)
    (rmi : ∀ {h s}, Reached installed h s → MachineInv s) :
    (∀ joint start id, run.jointStart = some joint → projectStart joint run.tid run.source run.sink = some start →
      (id = run.source ∨ id = run.sink) → Llama2c.pipeBytes start id = Llama2c.pipeBytes joint id) →
    ∃ s, runqLaunch gateElf b a.req a.weights run s := by
  intro pipes
  obtain ⟨joint,actual⟩ := Option.isSome_iff_exists.mp started
  obtain ⟨start, loaded, setup⟩ := GateContract.exec_launch_state h e auth col actual rmi
  obtain ⟨exec,index,launched,rfl⟩ := exec_of_projection col.projection actual
  have member := List.mem_of_getElem? index
  obtain ⟨_,_,inv⟩ := h.invariantZdr
  let j := projectionExecIndex tr q run.tid
  obtain ⟨reach,framed⟩ := prefix_through inv index
  have ident := Option.some.inj (h.installed.symm.trans installed_eq)
  have selected : SelectedExec (tr.edges.take j) exec run.tid :=
    ⟨⟨tr,q,run,i,ident ▸ e.index,col.projection,rfl,actual,rfl,index⟩,launched⟩
  have files := exec_projected_files_of_model reach framed setup.fileLayout
    (Files.model_features_history reach fun _ mem =>
      metadata_edge_before_exec_proved reach selected rmi mem) setup.projected
  obtain ⟨t,table,r,w,taskAt,tableAt,stdio,_⟩ := (inv.edges exec member).exec run.tid launched
  obtain ⟨t',u,tab,tAt,uAt,tabAt,uTab⟩ := project_exec_table setup.projected
  obtain rfl := Option.some.inj (tAt.symm.trans taskAt)
  obtain rfl := Option.some.inj (tabAt.symm.trans tableAt)
  have ceiling := h.boot.2.2.1
  refine ⟨loaded, (GateContract.launch_inputs h e auth col).header, ?_, ?_⟩
  · simpa only [ceiling] using setup.loadedFrom
  · rw [actual]
    exact ⟨start,setup.projected,project_exec_view setup.projected setup.view,files,
      ⟨u,_,r,w,uAt,uTab,stdio,setup.capacity _ _ taskAt tableAt⟩,
      (project_exec_fd setup.projected 0).trans setup.stdinFd, (project_exec_fd setup.projected 1).trans setup.stdoutFd,
      setup.writers.1,setup.writers.2,setup.reader,
      (pipes _ _ _ actual setup.projected (.inl rfl)).trans (setup.input.trans (launch_stdin a.req)),
      (pipes _ _ _ actual setup.projected (.inr rfl)).trans setup.output⟩

set_option linter.unusedVariables false in
/-- The composed obligation. For a deadline the given cut excludes the delivery
edge. For a completed run also identify a decision list witnessing its full event sequence. -/
theorem Frame.childProjection_solo (h : FromBoot model b tr) (e : Emission model tr i q f bytes)
    {a : Inputs} (auth : Authenticated (received model tr) i a) {run : ChildRun} {st : UInt32}
    (col : Collected tr q run st) (started : run.jointStart.isSome = true) {s : KernelState} (launch : runqLaunch gateElf b a.req a.weights run s)
    (safe : Llama2c.PrefixSafe s run.tid soloPorts) (unfinished : Bool)
    (cut : if unfinished then ∃ pre, deadlinePrefix run.tid (attemptEdges tr q) = some pre ∧
      pre = (attemptEdges tr q).take pre.length ∧ pre.length < (attemptEdges tr q).length
      else st.toNat % 128 ≠ Signal.SIGKILL) :
    ∃ final, Replay run.tid run.sink soloPorts.sink s run.steps final unfinished ∧
      jointOutput run = (if run.jointStart.isNone then .empty else octets (Llama2c.pipeBytes final soloPorts.sink)) ∧
      (unfinished = false → ∃ ds, (Ladder.trace P s ds).events = run.steps.flatMap Edge.events) := by
  obtain rfl := Option.some.inj (h.installed.symm.trans installed_eq)
  obtain ⟨last,w,inv⟩ := h.invariantZdr
  obtain ⟨joint,atExec⟩ := Option.isSome_iff_exists.mp started
  obtain ⟨root,ds,boot,rfl⟩ := h.execution
  have recorded : Extra.EngineReplay.Recorded (trace root ds).edges i q run joint :=
    ⟨e.index,col.projection,atExec⟩
  have origin := Extra.EngineReplay.origin_of_trace last h.boot boot col.projection atExec
  obtain ⟨final,replay,stdout,events⟩ := inv.extra.replay.finish recorded origin launch unfinished (by
    intro complete ran
    have natural : st.toNat % 128 ≠ Signal.SIGKILL := by simpa [complete] using cut
    exact FrameProofs.published_exit_of_wait col.projection col.child
      (fun survived => (GateContract.natural_wait h e col survived natural).2) ran)
  refine ⟨final,replay,?_,events⟩
  have output : jointOutput run = octets (FrameProofs.sinkAtEnd run.sink
      (Llama2c.pipeBytes joint run.sink) run.steps) := by
    simp only [jointOutput,atExec,FrameProofs.sinkAtEnd]
    cases run.steps.getLast? <;> rfl
  simp [output,atExec,stdout]

end ProvableZdr.Gate.Proof
