import ProvableZdr.Gate.Proof.PublicSiteCensus
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturnClosed
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.InitialRecordAt
import ProvableZdr.Gate.Proof.EngineProjection.Cases
import ProvableZdr.Gate.Proof.WriteMachineHistory
import ProvableZdr.Gate.Proof.Sub.ReplySite.ErrorEffect
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineAtCopy
import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.Sub.KfProvenance.Final
import ProvableZdr.Gate.Contracts.Reply.Classified
import ProvableZdr.Gate.Contracts.Reply.EdgeCut
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision
import ProvableZdr.Gate.Contracts.Wire.SendOrigin
import ProvableZdr.Gate.Contracts.Wire.SendOrigin
import ProvableZdr.Gate.Contracts.Reply.EdgeCut
import ProvableZdr.Gate.Contracts.Wire.ReadFrameClassified
import ProvableZdr.Gate.Contracts.Reply.ReleaseTime
import ProvableZdr.Gate.Contracts.Wire.ReadyResumeWait
import ProvableZdr.Gate.Contracts.Wire.WritePolicy
import ProvableZdr.Gate.Contracts.Cleanup.TerminalTurn
import ProvableZdr.Gate.Contracts.Wire.Covered
import ProvableZdr.Gate.Contracts.Cleanup.PauseFrame
import ProvableZdr.Gate.Contracts.Cleanup.PauseGuard
import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadCall
import ProvableZdr.Gate.Proof.Sub.ChildExec.LaunchUnread
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Read
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import ProvableZdr.Gate.Proof.SoloAtCall
import ProvableZdr.Gate.Contracts.BootEntry
import ProvableZdr.Gate.Contracts.Launch.Sleep
import ProvableZdr.Gate.Contracts.Launch.ClockFlags
import ProvableZdr.Gate.Proof.Certificates
import ProvableZdr.Gate.Proof.NetworkControl
import ProvableZdr.Gate.Proof.NetworkWire
import ProvableZdr.Gate.Proof.SocketTable
import ProvableZdr.Gate.Proof.EngineSafety
import ProvableZdr.Gate.Proof.ReceiveEndSilent
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadCensus
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

private theorem launch_wrapper_policy {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (i : StepInputs) (wrapper : LaunchSyscallSite s) (site : Site) :
    match Engine.step P s (.run i) with
    | .next u es => ∃ v, Effect installed h w ⟨s,.run i,u,es⟩ v ∧
        SitePolicy site (planned installed h w) (planned installed (h ++ [⟨s,.run i,u,es⟩]) v) ∧
        ((installed.nsm.observe ⟨s,.run i,u,es⟩).1 ≠ [] → site = .attest)
    | .reject => True
    | .gap g => g.isEnvironment = true
    | .brokenInvariant _ => False := by
  obtain ⟨u, step, effect, plan, silent⟩ := launch_syscall_effect inv active i wrapper
  rw [step]
  exact ⟨w, effect, .inl plan, fun emits => (emits silent).elim⟩

namespace GateContract
theorem bootHeartbeat : GateCase .boot := by
  intro h s w d inv net engine atSite
  have coverage : Boot.EmissionCoverage :=
    Boot.emissionCoverage_of_ledger Sub.Pid1Sites.bootLedger_of_inv
      Sub.EmitCuts.BootReturn.bootReturnState
  exact siteCase stepSafe machineInv_step cut_arrival effect_machine_fields .boot
    (Boot.siteEmission_of_coverage coverage
      (fun inv mi step => effect_edge_facts inv mi (machineInv_step inv mi step) step)
      machineInv_step)
    h s w d inv (reached_machineInv inv) net engine atSite

open Contracts.Wire in
/-- The measured read loop runs in a receiving phase on the second socket. The handler supplies
the copied bytes. Its kernel frame, monitor index and wrapper successor are the inputs to
`readCallOutcome_of` (`Pid1Entries.readCallOutcome_holds`). -/
theorem readHeaderBody.readCall {h s w d u es c} (inv : Invariant installed h s w)
    (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ((monAt installed h).session.pending.size < 8 → Receiving (monAt installed h).session.phase) ∧
      (socketHistory installed (history h)).creations = 2 ∧ ReadKernelFrame ⟨s,d,u,es⟩ ∧
      ReadReplyData h ⟨s,d,u,es⟩ c ∧ ReadSuccessor h ⟨s,d,u,es⟩ w := by
  obtain ⟨reading, rest⟩ := Pid1Entries.readCallOutcome_holds h s w d u es c inv
    (reached_machineInv inv) site step call pid nr
  exact ⟨fun _ => reading, rest⟩

/-- The read site's call census (`Pid1Entries.readWireSiteSteps`: every completed PID-1 call there
is a `read`) and quiet-effect preservation imply this branch. -/
theorem readHeaderBody.otherStep {h s w d u es} (inv : Invariant installed h s w)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (site : gateSite h s d = .readFrame) (off : ¬GateCase.Covered h s d)
    (step : Engine.step P s d = .next u es)
    (other : ¬∃ c, (Edge.mk s d u es).call = some c ∧ c.nr = 0) :
    es.filterMap installed.vsock.output = [] ∧ Effect installed h w ⟨s,d,u,es⟩ w ∧
      (installed.nsm.observe ⟨s,d,u,es⟩).1 = [] := by
  apply quiet_other_of_wire_site @reached_machineInv @machineInv_step @cut_arrival
    @effect_machine_fields Pid1Entries.readWireSiteSteps (by decide) inv net engine site step
  rintro ⟨c, call, _, nr⟩
  exact other ⟨c, call, nr⟩

/-- Classify an accepted read-site edge using only the call and quiet-successor facts. -/
theorem readHeaderBody.accepted {h s w d u es} (inv : Invariant installed h s w)
    (net : NetworkDecision d = false) (engine : engineTurn s d = false)
    (atSite : gateSite h s d = .readFrame) (covered : ¬GateCase.Covered h s d)
    (step : Engine.step P s d = .next u es) : Contracts.Wire.ReadDecision h s w d := by
  have owner := gateSite_parent_of_ne_launch atSite (by decide)
  let e := Edge.mk s d u es
  by_cases read : ∃ c, e.call = some c ∧ c.nr = 0
  · obtain ⟨c, call, nr⟩ := read
    have acting : actor s d = some c.tid := Contracts.Reply.call_actor call
    have pid : c.tid = pid1 := by
      apply Classical.byContradiction
      intro other
      simp [gateSite, acting, other] at atSite
    obtain ⟨header, second, kernel, reply, successor⟩ :=
      readHeaderBody.readCall inv owner step call pid nr
    have reading : Contracts.Wire.Receiving (monAt installed h).session.phase := by
      apply Classical.byContradiction
      intro idle
      exact idle (header (inv.endpoint.memory.sendPending idle))
    exact .kernel (by rw [step]; exact ⟨reading, second, c, call, pid, nr, kernel, reply, successor⟩)
  · obtain ⟨wire, effect, nsm⟩ := readHeaderBody.otherStep inv net engine atSite covered step read
    exact .quiet step wire effect (by simp [planned, framesAt, sessionFrames, vsockOut, wire]) nsm

/-- The classifier owned by the wire sites, specialized to a sealed write.
This expands to WireSiteCoverage site SendDecision in the integration build. -/
abbrev SealedWriteCoverage (site : Site) : Prop :=
  ∀ h s w d, Invariant installed h s w → NetworkDecision d = false → engineTurn s d = false →
    gateSite h s d = site → Contracts.Wire.DecisionCoverage h s w d (Contracts.Wire.SendCall h w)

private theorem sendOfCoverage {site : Site} (writes : site.writes) (coverage : SealedWriteCoverage site) : GateCase site := by
  intro h s w d inv net turn atSite
  have owner : siteAt h s = site := by
    unfold gateSite at atSite
    split at atSite
    · split at atSite
      · rw [←atSite] at writes
        simp [Site.writes] at writes
      · exact atSite
    · exact atSite
  exact Contracts.Reply.classified_send inv owner writes (coverage h s w d inv net turn atSite)

/-- `launchChild`, case: uncovered, not the wrapper syscall site and not a PID-1 nanosleep interrupt. -/
theorem launchChild.other (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (inv : Invariant installed h s w) (net : NetworkDecision d = false) (gate : engineTurn s d = false)
    (site : gateSite h s d = .launch) (covered : ¬GateCase.Covered h s d)
    (wrapper : ¬∃ i : StepInputs, d = .run i ∧ gateUser s ∧ LaunchSyscallSite s)
    (wake : ¬∃ (task : Task) (entry : SyscallEntry) (timer : Sleep) (answers : List Syscalls.Answer),
      s.external.task? pid1 = some task ∧ task.phase = .blocked entry (.sleep timer) ∧
      s.external.current ≠ some pid1 ∧ d = .resume pid1 (.interrupt :: answers)) :
    GatePost .launch h s w d :=
  Sub.ChildExec.launchOther_of_suffix Sub.PostForkAttempts.outputUnreadSuffix h s w d inv net gate site covered

theorem launchChild : GateCase .launch := by
  intro h s w d inv net gate site
  by_cases covered : GateCase.Covered h s d
  · exact GateCase.post_of_quiet _ (GateCase.quiet_of_covered inv covered)
  by_cases wrapper : ∃ i : StepInputs, d = .run i ∧ gateUser s ∧ LaunchSyscallSite s
  · obtain ⟨i, rfl, active, pc⟩ := wrapper
    exact launch_wrapper_policy inv active i pc _
  by_cases wake : ∃ (task : Task) (entry : SyscallEntry) (timer : Sleep) (answers : List Syscalls.Answer),
      s.external.task? pid1 = some task ∧ task.phase = .blocked entry (.sleep timer) ∧
      s.external.current ≠ some pid1 ∧ d = .resume pid1 (.interrupt :: answers)
  · obtain ⟨task, entry, timer, answers, found, blocked, off, rfl⟩ := wake
    unfold GatePost
    rw [Cleanup.pid1_nanosleep_reject_interrupt answers found blocked off (inv.endpoint.pid1Quiet.not_pending found)]
    trivial
  · exact launchChild.other h s w d inv net gate site covered wrapper wake

theorem sendReplyOfCoverage (coverage : SealedWriteCoverage .reply) : GateCase .reply :=
  sendOfCoverage (by simp [Site.writes]) coverage

theorem sendReply (coverage : SealedWriteCoverage .reply) : GateCase .reply :=
  sendReplyOfCoverage coverage

theorem cleanup_post_of_cut {h s w d} (inv : Invariant installed h s w)
    (site : gateSite h s d = .cleanup) (cut : Cleanup.ReleaseTurn s d) : GatePost .cleanup h s w d := by
  have owner : siteAt h s = .cleanup := by
    cases act : actor s d with
    | none => simpa [gateSite,act] using site
    | some t =>
      by_cases parent : t = pid1
      · simpa [gateSite,act,parent] using site
      · simp [gateSite,act,parent] at site
  rcases Cleanup.release_turn inv owner cut with rejected | ⟨u,run,effect,plan,silent⟩
  · simp [GatePost,rejected]
  · unfold GatePost
    rw [run]
    exact ⟨w,effect,Or.inl plan,fun emits => (emits silent).elim⟩

/-- The cleanup site uses the invariant archive to classify every non-release turn. -/
theorem terminalCleanup : GateCase .cleanup := by
  intro h s w d inv net engine site
  by_cases cut : Cleanup.ReleaseTurn s d
  · exact cleanup_post_of_cut inv site cut
  · exact terminalCleanup.notReleaseTurn_of_source h s w d inv inv.sourceFacts net engine site cut

/-- REPLACES `GateContract.nonNetworkSocketChange`: the same per-edge socket-family check, with
the source invariant in place of a bare `Reached` premise. A non-network kernel decision that
installs or changes a socket record at `id` runs a permitted call (`calls`): the measured
`socket` (41) sites request `AF_VSOCK` (`Coverage.Pid1CallRegisters.socket`) and the children
issue no `socket` call (`ChildCalls`), so the new record has a VSOCK protocol state; `connect`,
`close` and the VSOCK transfer handlers keep the family of an existing record (`protocols`).
The old leaf's statement implies this one (`Checks/invariant-extra.lean`). -/
theorem nonNetworkSocketChange_of_source {h s w d u es id sock} (inv : Invariant installed h s w)
    (protocols : OnlyVsockSockets s.external) (task : TaskDecision d = true)
    (step : Engine.step P s d = .next u es)
    (calls : ∀ c, (Edge.mk s d u es).call = some c → permittedCall installed ⟨s,d,u,es⟩ c)
    (changed : s.external.socket? id ≠ some sock) (lookup : u.external.socket? id = some sock) :
    VsockProtocol sock := by
    have mi := reached_machineInv inv
    have next : OnlyVsockSockets u.external := by
      cases d with
      | run inputs => exact MachineInv.sockets_step_run inv mi step
      | reply answers => exact MachineInv.sockets_step_reply inv mi step
      | resume tid answers => exact MachineInv.sockets_step_resume inv mi step
      | schedule tid => exact MachineInv.sockets_step_schedule inv mi step
      | trigger id answers => simp [TaskDecision] at task
      | network id event => simp [TaskDecision] at task
      | externalPipeEnd _ => external_pipe_end
      | reapExternal pid => simp [TaskDecision] at task
    exact next id sock lookup

/-- Socket protocols along the invariant's archive: each edge uses its own source invariant and
its recorded permission (`inv.edges`). -/
private theorem protocols_of_invariant {h s w} (inv : Invariant installed h s w) :
    OnlyVsockSockets s.external := by
  suffices ∀ {g s}, Reached installed g s → ∀ {cursor}, Invariant installed g s cursor →
      OnlyVsockSockets s.external from this inv.reached inv
  intro g s reach
  induction reach with
  | boot _ loaded =>
    intro _ _ id sock found
    rw [boot_socket_none loaded id] at found
    contradiction
  | @snoc hist before decision after events _ step ih =>
    intro cursor archive
    let e : Edge := ⟨before, decision, after, events⟩
    obtain ⟨prior, snapshot⟩ := archive.prefix hist.length e (by simp [e])
    have source : Invariant installed hist before prior := by simpa [e] using snapshot
    have protocols := ih source
    by_cases net : NetworkDecision decision = true
    · cases decision <;> try contradiction
      exact network_protocols protocols step
    · intro id sock found
      by_cases present : before.external.socket? id = some sock
      · exact protocols id sock present
      · by_cases task : TaskDecision decision = true
        · exact nonNetworkSocketChange_of_source source protocols task step
            (archive.edges e (List.mem_append_right _ (List.mem_singleton_self _))).permitted present found
        · have tables : after.external.sockets = before.external.sockets := by
            cases decision <;> first | contradiction | exact trigger_sockets step | exact reap_sockets step | external_pipe_end
          exact (present (by simpa only [KernelData.socket?,tables] using found)).elim

theorem vsockProtocols {h s w} (inv : Invariant installed h s w) :
    ∀ id sock, s.external.socket? id = some sock → ∃ st, sock.protocolState = .vsock st :=
  protocols_of_invariant inv

/-- The historical read/send/pipe witnesses persist across accepted peer traffic.
The network transition may change queue credit and reset every VSOCK stream. -/
theorem networkRefinement {h s w id event u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.network id event) = .next u es)
    (view : engineSocketView u = engineSocketView s)
    (empty : es = [])
    (crypto : Control.LiveCrypto h s → Control.LiveCrypto (h ++ [⟨s,.network id event,u,es⟩]) u)
    (scrub : Control.ScrubProgress (h ++ [⟨s,.network id event,u,es⟩]) u)
    (kill : KillCut installed (h ++ [⟨s,.network id event,u,es⟩]) u)
    (images : Control.ImageLayout (h ++ [⟨s,.network id event,u,es⟩]) u)
    (dispatcher : Control.DispatcherFrame u) (pages : Control.PrivateWrites u.external)
    (separate : Control.PrivateBacking u)
    (lifetime : ChildLifetime (h ++ [⟨s,.network id event,u,es⟩]) u) :
    Refinement installed (h ++ [⟨s,.network id event,u,es⟩]) u w := by
  have mon := (network_observations (h := h) (network_silent step empty) empty).2
  have same := congrArg EngineSocketView.machine view
  refine ⟨?_, ?_, ?_, kill, lifetime⟩
  · intro _
    have prior : h ≠ [] := by
      obtain ⟨sock,found,_⟩ := network_enabled_of_step step
      cases inv.reached with
      | boot _ loaded => rw [boot_socket_none loaded id] at found; contradiction
      | snoc prev _ => simp
    exact (inv.endpoint.refined.wire prior).network step empty
  · apply Successor.attempts_quiet (e := ⟨s,.network id event,u,es⟩) inv.endpoint.refined.attempts rfl
    · have stable := congrArg Monitor.attempts mon
      exact stable
    · rfl
    · intro tid
      rfl
    · intro tid _
      rfl
    · exact empty
    · intro tid
      have stable := congrArg (fun k : KernelState => k.external.task? tid) same
      exact stable
    · intro pid
      have stable := congrArg (fun k : KernelState => k.external.process? pid) same
      exact stable
  · apply Successor.machine_of_layout images scrub dispatcher pages separate
    · intro active
      have sel := congrArg Control.selected same
      change Control.selected u = Control.selected s at sel
      have setup := inv.endpoint.refined.machine.syscall (sel ▸ active)
      have star := congrArg (fun k : KernelState => k.IA32_LSTAR) same
      have sce := congrArg (fun k : KernelState => k.IA32_EFER.SCE) same
      exact ⟨star.trans setup.lstar,sce.trans setup.sce⟩
    · intro active
      have sel := congrArg Control.selected same
      change Control.selected u = Control.selected s at sel
      rcases inv.endpoint.refined.machine.control (sel ▸ active) with gate | live
      · exact .inl (gate.network view)
      · exact .inr (crypto live)

theorem networkFacts {h s w id event u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.network id event) = .next u es)
    (view : engineSocketView u = engineSocketView s) :
    ChildFacts h w ⟨s,.network id event,u,es⟩ := by
  have empty := network_no_events (vsockProtocols inv) step
  have frame := network_silent step empty
  obtain ⟨inputs, mon⟩ := network_observations (h := h) frame empty
  refine ⟨frame, by intro c call; contradiction, network_edge inv step view, ?_,
    cuts_of_view inv view inputs (by rw [mon]) (by rw [mon]), overflow_of_view inv view mon,
    networkRefinement inv step view empty
      (fun live => live.peer (by intro i impossible; contradiction) step)
      (Control.network_scrub_of_guard inv.endpoint.refined.machine.scrub view
        (fun guard => Cleanup.pause_guard_network guard (vsockProtocols inv) step))
      (network_killCut inv.endpoint.refined.kill view mon)
      (Control.network_images inv.endpoint.refined.machine.images view)
      (Control.network_dispatcher inv.endpoint.refined.machine.dispatcher view)
      (Control.network_privateWrites inv.endpoint.refined.machine.privateWrites view)
      (Control.network_backingPages inv.endpoint.refined.machine.backingPages view)
      (network_lifetime inv.endpoint.refined.lifetime view),
    network_pid1Quiet inv.endpoint.pid1Quiet view, network_pid1Process inv.endpoint.pid1Process view,
    network_noKvm inv.endpoint.noKvm view⟩
  · rw [mon]
    exact inv.endpoint.monitor

/-- Apply the reached /engine image's instruction, syscall and lifecycle contracts
in the joint state. Paired stdio lookups are available for each selected child.
For syscall entry, return ChildFrame.enter with its actual kernel transition. -/
theorem engineProjection {h s w d} (inv : Invariant installed h s w)
    (turn : engineTurn s d = true) (engine : Llama2c.PrefixConfined engineElf)
    (stdio : ∀ c : Child, c.At s.external → PairedDescriptors c s.external) :
    match Engine.step P s d with
    | .next u es => ChildFacts h w ⟨s,d,u,es⟩
    | .reject => True
    | .gap g => g.isEnvironment = true ∨ StopReplay h s d (.gap g)
    | .brokenInvariant why => StopReplay h s d (.brokenInvariant why) :=
  EngineProjectionCases.project inv turn engine stdio
end GateContract

theorem GateContract.replySiteCoverage : GateContract.SealedWriteCoverage .reply :=
  Sub.ReplySite.coverage_of_copy Sub.SealSite.waitingAtCopy Sub.SealSite.replyDeadlineBytes

private theorem post_of_gatePost {h s w d} (con : GatePost (gateSite h s d) h s w d) :
    Post installed h s w d := by
  unfold GatePost at con
  unfold Post
  cases step : Engine.step P s d <;> rw [step] at con
  all_goals first | exact con | exact ⟨con.choose, con.choose_spec.1⟩

/-- The gate case is required only for this decision at its source history. -/
theorem joint_step_at {h s w d} (inv : Invariant installed h s w)
    (covered : NetworkDecision d = false → engineTurn s d = false →
      GatePost (gateSite h s d) h s w d) : Post installed h s w d := by
  by_cases net : NetworkDecision d = true
  · cases d <;> try contradiction
    case network id event =>
      rcases vsock_decision (p := P) s id event with reject | gap | ⟨u,es,step,view⟩
      · simp [Post, reject]
      · simp only [Post, gap]
        rfl
      · unfold Post
        rw [step]
        exact ⟨w, child_effect inv (GateContract.networkFacts inv step view)⟩
  · cases eng : engineTurn s d with
    | false => exact post_of_gatePost (covered (Bool.eq_false_iff.mpr net) eng)
    | true =>
      have facts := GateContract.engineProjection inv eng Engine.prefixConfined (fun c => pairedDescriptors c s.external)
      unfold Post
      cases hs : Engine.step P s d <;> rw [hs] at facts
      case next => exact ⟨w, child_effect inv facts⟩
      case reject => trivial
      case gap g => exact facts.elim id (fun replay => ((replay.safe Engine.prefixConfined).1 g rfl).elim)
      case brokenInvariant why => exact (facts.safe Engine.prefixConfined).2 why rfl

theorem joint_step_of_cases (covered : ∀ site, GateCase site) : Preserves installed :=
  fun h s w inv d => joint_step_at inv (fun net engine => covered _ h s w d inv net engine rfl)

end ProvableZdr.Gate.Proof
