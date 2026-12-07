import ProvableZdr.Gate.Proof.Skeleton.Zdr
import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.Machine.Pid1NotExec
import ProvableZdr.Gate.Proof.Machine.Cut.Arrival
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Proof.ReadEmission
import ProvableZdr.Gate.Proof.AttestSiteEmission
import ProvableZdr.Gate.Proof.WriteSiteAssembly
import ProvableZdr.Gate.Proof.ReadySealCaller
import ProvableZdr.Gate.Proof.WriteMachineHistory
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs
import ProvableZdr.Gate.Proof.Release
import ProvableZdr.Gate.Contracts.Receive.ReqEndControl
import ProvableZdr.Gate.Contracts.Receive.WeightsControl
import ProvableZdr.Gate.Contracts.Receive.LoadControlSite
import ProvableZdr.Gate.Contracts.Receive.MainStackLoad
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.AttestReturnPremises
import ProvableZdr.Gate.Proof.AttestSiteSteps
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.AttestPremises
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.EntryWire
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RefinementWire
import ProvableZdr.Gate.Proof.Sub.CryptoLate.AttestReturnKey
import ProvableZdr.Gate.Proof.Sub.Port.AttestValidAssembly
import ProvableZdr.Gate.Proof.Sub.Port.AttestCutsGate
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Contracts.Launch.DeadlinesClosed
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsWire
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! Fills every `ZdrObligations` field from the current lemmas, one named theorem per
field. The sorry-leaf audit of `zdr` runs once, outside the build, in
`Skeleton/InstanceAudit.lean` (build.sh's leaf-audit step). -/

namespace ProvableZdr.Gate.Proof.ZdrInstance
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open ProvableZdr.Gate.Proof

theorem productive : ProductiveBoot installed gateElf := GateContract.qemuFirstInstruction

theorem bootInv : ∀ b s, BootOk installed gateElf b → sBoot installed gateElf b = some s →
    Invariant installed [] s {} := by
  intro b s ok loaded
  obtain ⟨pc, fds⟩ := GateContract.bootEntry ok loaded
  first
  | exact empty_invariant ok loaded pc fds (Control.boot loaded) (Cleanup.boot_pid1_signals_quiet loaded)
      (boot_pid1_process loaded) (boot_noKvm loaded) (boot_low_pages ok loaded)
  | exact empty_invariant ok loaded pc fds (Control.boot loaded) (Cleanup.boot_pid1_signals_quiet loaded)
      (boot_pid1_process loaded) (boot_noKvm loaded)

theorem bootMachine : ∀ b s, BootOk installed gateElf b → sBoot installed gateElf b = some s →
    MachineInv s := fun _ _ ok loaded => MachineInv.boot ok loaded

theorem socketsStep : FieldStep fun u => OnlyVsockSockets u.external := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.sockets_step_run inv mi step
  case reply => exact MachineInv.sockets_step_reply inv mi step
  case resume => exact MachineInv.sockets_step_resume inv mi step
  case schedule => exact MachineInv.sockets_step_schedule inv mi step
  case trigger => exact MachineInv.sockets_step_trigger inv mi step
  case network => exact MachineInv.sockets_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.sockets_step_reapExternal inv mi step

theorem engineSocketsStep : FieldStep fun u => EngineSocketFree u := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.engineSockets_step_run inv mi step
  case reply => exact MachineInv.engineSockets_step_reply inv mi inv.childSource step
  case resume => exact MachineInv.engineSockets_step_resume inv mi step
  case schedule => exact MachineInv.engineSockets_step_schedule inv mi step
  case trigger => exact MachineInv.engineSockets_step_trigger inv mi step
  case network => exact MachineInv.engineSockets_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.engineSockets_step_reapExternal inv mi step

theorem timersStep : FieldStep fun u => Timerfd.NoTimerfd u.external := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.timers_step_run inv mi step
  case reply => exact MachineInv.timers_step_reply inv mi step
  case resume => exact MachineInv.timers_step_resume inv mi step
  case schedule => exact MachineInv.timers_step_schedule inv mi step
  case trigger => exact MachineInv.timers_step_trigger inv mi step
  case network => exact MachineInv.timers_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.timers_step_reapExternal inv mi step

theorem peerPagesStep : FieldStep fun u => peerPages u.external := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.peerPages_step_run inv mi step
  case reply => exact MachineInv.peerPages_step_reply inv mi step
  case resume => exact MachineInv.peerPages_step_resume inv mi step
  case schedule => exact MachineInv.peerPages_step_schedule inv mi step
  case trigger => exact MachineInv.peerPages_step_trigger inv mi step
  case network => exact MachineInv.peerPages_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.peerPages_step_reapExternal inv mi step

theorem masksStep : FieldStep fun u => MachineSignals.NoTaskBlocksSigkill u ∧ MachineSignals.ActiveSigkillQueuedDying u := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.masks_step_run inv mi step
  case reply => exact MachineInv.masks_step_reply inv mi step
  case resume => exact MachineInv.masks_step_resume inv mi step
  case schedule => exact MachineInv.masks_step_schedule inv mi step
  case trigger => exact MachineInv.masks_step_trigger inv mi step
  case network => exact MachineInv.masks_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.masks_step_reapExternal inv mi step

theorem defaultActionsStep : FieldStep fun u => Files.defaultActions u.external := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.defaultActions_step_run inv mi step
  case reply => exact MachineInv.defaultActions_step_reply inv mi step
  case resume => exact MachineInv.defaultActions_step_resume inv mi step
  case schedule => exact MachineInv.defaultActions_step_schedule inv mi step
  case trigger => exact MachineInv.defaultActions_step_trigger inv mi step
  case network => exact MachineInv.defaultActions_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.defaultActions_step_reapExternal inv mi step

theorem procsStep : FieldStep fun u => ∃ child : Option Tid, Procs.Facts u.external child := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.procs_step_run inv mi step
  case reply => exact MachineInv.procs_step_reply inv mi step
  case resume => exact MachineInv.procs_step_resume inv mi step
  case schedule => exact MachineInv.procs_step_schedule inv mi step
  case trigger => exact MachineInv.procs_step_trigger inv mi step
  case network => exact MachineInv.procs_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.procs_step_reapExternal inv mi step

theorem fdsStep : FieldStep fun u => Pid1Fds u := by
  intro h s w d u es inv mi step
  cases d
  case run =>
    exact MachineInv.fds_step_run inv mi (Sub.Pid1OpenSites.siteFacts inv inv.sourceFacts) step
  case reply =>
    exact MachineInv.fds_step_reply inv mi (Sub.Pid1OpenSites.siteFacts inv inv.sourceFacts)
      inv.childSource step
  case resume => exact MachineInv.fds_step_resume inv mi step
  case schedule =>
    exact MachineInv.fds_step_schedule inv mi (Sub.Pid1OpenSites.siteFacts inv inv.sourceFacts) step
  case trigger => exact MachineInv.fds_step_trigger inv mi step
  case network => exact MachineInv.fds_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.fds_step_reapExternal inv mi step

theorem file7Step : FieldStep fun u => Files.File7 u.external := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.file7_step_run inv mi step
  case reply => exact MachineInv.file7_step_reply inv mi step
  case resume => exact MachineInv.file7_step_resume inv mi step
  case schedule => exact MachineInv.file7_step_schedule inv mi step
  case trigger => exact MachineInv.file7_step_trigger inv mi step
  case network => exact MachineInv.file7_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.file7_step_reapExternal inv mi step

theorem pid1Step : FieldStep fun u => Pid1Facts u := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.pid1_step_run inv mi step
  case reply => exact MachineInv.pid1_step_reply inv mi step
  case resume => exact MachineInv.pid1_step_resume inv mi step
  case schedule => exact MachineInv.pid1_step_schedule inv mi step
  case trigger => exact MachineInv.pid1_step_trigger inv mi step
  case network => exact MachineInv.pid1_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.pid1_step_reapExternal inv mi step

theorem pid1CtxStep : FieldStep fun u => Coverage.Pid1Ctx u := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.pid1Ctx_step_run inv mi step
  case reply => exact MachineInv.pid1Ctx_step_reply inv mi step
  case resume => exact MachineInv.pid1Ctx_step_resume inv mi step
  case schedule => exact MachineInv.pid1Ctx_step_schedule inv mi step
  case trigger => exact MachineInv.pid1Ctx_step_trigger inv mi step
  case network => exact MachineInv.pid1Ctx_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.pid1Ctx_step_reapExternal inv mi step

theorem pid1StackStep : FieldStep fun u => Coverage.Pid1Stack u := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.pid1Stack_step_run inv mi step
  case reply => exact MachineInv.pid1Stack_step_reply inv mi step
  case resume => exact MachineInv.pid1Stack_step_resume inv mi step
  case schedule => exact MachineInv.pid1Stack_step_schedule inv mi step
  case trigger => exact MachineInv.pid1Stack_step_trigger inv mi step
  case network => exact MachineInv.pid1Stack_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.pid1Stack_step_reapExternal inv mi step

theorem seccompStep : FieldStep fun u => Seccomp u := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.seccomp_step_run inv mi step
  case reply => exact MachineInv.seccomp_step_reply inv mi step
  case resume => exact MachineInv.seccomp_step_resume inv mi step
  case schedule => exact MachineInv.seccomp_step_schedule inv mi step
  case trigger => exact MachineInv.seccomp_step_trigger inv mi step
  case network => exact MachineInv.seccomp_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.seccomp_step_reapExternal inv mi step

theorem childCallsStep : FieldStep fun u => ChildCalls u := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.childCalls_step_run inv mi step
  case reply => exact MachineInv.childCalls_step_reply inv mi inv.childSource step
  case resume => exact MachineInv.childCalls_step_resume inv mi step
  case schedule => exact MachineInv.childCalls_step_schedule inv mi step
  case trigger => exact MachineInv.childCalls_step_trigger inv mi step
  case network => exact MachineInv.childCalls_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.childCalls_step_reapExternal inv mi step

theorem childFdsStep : FieldStep fun u => ChildFds u := by
  intro h s w d u es inv mi step
  cases d
  case run => exact MachineInv.childFds_step_run inv mi step
  case reply =>
    exact MachineInv.childFds_step_reply inv mi inv.childSource
      (KernelFrame.all_entries_backed inv inv.sourceFacts) step
  case resume => exact MachineInv.childFds_step_resume inv mi step
  case schedule => exact MachineInv.childFds_step_schedule inv mi step
  case trigger => exact MachineInv.childFds_step_trigger inv mi step
  case network => exact MachineInv.childFds_step_network inv mi step
  case externalPipeEnd => external_pipe_end
  case reapExternal => exact MachineInv.childFds_step_reapExternal inv mi step

theorem ioctlPendingStep : FieldStep fun u => Coverage.IoctlPending u := by
  intro h s w d u es inv mi step
  exact Fields.IoctlPending.step inv mi (pid1CtxStep inv mi step) step

private theorem emissionOfGateCase {site : Site} (covered : GateCase site) : SiteEmission MachineInv site :=
  fun h s w d _ _ inv _ net turn atSite _ _ => covered h s w d inv net turn atSite

theorem siteBoot : SiteEmission MachineInv .boot := emissionOfGateCase GateContract.bootHeartbeat

theorem siteReadFrame : SiteEmission MachineInv .readFrame := by
  apply GateContract.readFrameEmission
  intro h s w d u es inv _ net turn atSite step _
  by_cases covered : GateCase.Covered h s d
  · exact .covered covered
  · exact GateContract.readHeaderBody.accepted inv net turn atSite covered step

theorem siteLaunch : SiteEmission MachineInv .launch := emissionOfGateCase GateContract.launchChild

theorem siteReply : SiteEmission MachineInv .reply :=
  emissionOfGateCase (GateContract.sendReply GateContract.replySiteCoverage)

theorem siteCleanup : SiteEmission MachineInv .cleanup := emissionOfGateCase GateContract.terminalCleanup

/-! ATTEST site (`attest_site_emission`) and its premises. -/
theorem attestCensus : AttestSiteSteps MachineInv :=
  Pid1Crypto.attestCensus_of_region Coverage.gateTransferCoverage_local
    (Census.pid1OnlyStartEntersMain_of_coverage Coverage.gateTransferCoverage_local
      Receive.pid1VisibleKept_closed (fun inv => reached_machineInv inv))
    Pid1Phase.reply Pid1Phase.resume
    ProvableZdr.Gate.Proof.ZdrInstance.pid1LiveFramesOwn
    ProvableZdr.Gate.Proof.ZdrInstance.pid1RetAlignedOwn
    Receive.pid1VisibleKept_closed
    (fun inv => reached_machineInv inv)
/-- Machine-history obligation from the completed challenge through the PID 1
scalar retry loop, up to (and excluding) the current completion. -/
theorem attestRetryHistory {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c) :
    ∃ (pre later : List Edge) (nonce : ByteArray) (bad : List ByteArray), h = pre ++ later ∧
      (monAt installed pre).session.phase = .drawing nonce 0 ∧
      (∀ e ∈ later, Receive.AttestDrawEdge e) ∧ bad.length < 8 ∧
      (∀ b ∈ bad, b.size = 32 ∧ Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b = none) ∧
      ((rxAt installed later).draws = bad ∨
        ∃ key scalar, (rxAt installed later).draws = bad ++ [key] ∧ key.size = 32 ∧
          Standards.SECG.ECC.Keys.decodeSecret Hpke.domain key = some scalar) :=
  Pid1Crypto.attestRetryHistory_proof edge

theorem attestPhase : AttestReturnPhase MachineInv := by
  intro h s w d u es c edge
  obtain ⟨pre, later, nonce, bad, split, started, edges, bound, invalid, order⟩ :=
    attestRetryHistory edge
  rw [split, Receive.attest_draw_interval edges]
  rcases Receive.attest_phase_of_retry_draws started bound invalid order with nsm | ⟨n, drawing⟩
  · exact .inl nsm
  · exact .inr ⟨nonce, n, drawing⟩
theorem attestIoctlNsm : AttestIoctlNsmOk MachineInv :=
  Pid1Crypto.attestIoctlNsm_proof
theorem attestCuts : AttestReturnCuts MachineInv :=
  Sub.Port.attest_cuts_of_session attestCensus attestPhase fun {_ s _} inv active pc => by
    have n : s.RIP.toNat = 0x402d7e := by rw [pc]; rfl
    exact Sub.Kept.Session.rbx_session inv active (lo := 0x402bdf) (hi := 0x4030d6) (by decide +kernel)
      (by omega) (by omega)
theorem attestRefined : AttestReturnRefinement MachineInv :=
  Pid1Crypto.attestRefined_of_retained Sub.CryptoLate.attestReturnKey
theorem attestValid : AttestReturnValid MachineInv :=
  attest_return_valid_of_premises attestCensus attestPhase attestIoctlNsm
    ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept,
      Pid1Phase.start_kept, Pid1Phase.resume_kept⟩
    reached_machineInv Coverage.gateTransferCoverage_local Receive.pid1VisibleKept_closed
      pid1LiveFramesOwn pid1RetAlignedOwn
theorem attestFields : AttestReturnMachineFields MachineInv :=
  attest_return_machine_fields
    (step := fun inv mi step => machineInv_step inv mi step)
    (pid1 := fun mi => ⟨mi.pid1.pid1Quiet, mi.pid1.pid1Process, mi.pid1.noKvm⟩)
    (edges := fun edge target => effect_edge_facts edge.inv edge.machine target edge.step)

theorem siteAttest : SiteEmission MachineInv .attest :=
  attest_site_emission attestCensus attestPhase attestValid attestIoctlNsm attestCuts attestRefined
    attestFields

/-! Joint `MachineInv` induction from the field steps, plus the REQ and END receive sites
(`Contracts/Receive/ReqEndControl.lean`). -/
theorem machineStep {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) : MachineInv u :=
  ⟨socketsStep inv mi step, engineSocketsStep inv mi step, timersStep inv mi step,
    peerPagesStep inv mi step, masksStep inv mi step, defaultActionsStep inv mi step,
    procsStep inv mi step, fdsStep inv mi step, file7Step inv mi step, pid1Step inv mi step,
    pid1CtxStep inv mi step, pid1StackStep inv mi step, seccompStep inv mi step,
    childCallsStep inv mi step, childFdsStep inv mi step, ioctlPendingStep inv mi step⟩

/-- The machine invariant at every invariant state: a projection of the single history
induction along the invariant's archive (`Invariant.sourceFacts`). -/
theorem reachedMachineInv : Receive.ReachedMachineInv :=
  fun inv => reached_machineInv inv

theorem pid1NotExec : Receive.Pid1NotExec := ProvableZdr.Gate.Proof.pid1NotExec
theorem pid1VisibleKept : Receive.Pid1VisibleKept := Receive.pid1VisibleKept_closed

/-- A projection of the single history induction (`Coverage.gateTransferCoverage_local`). -/
theorem gateTransferCoverage : CallSetup.GateTransferCoverage :=
  Coverage.gateTransferCoverage_local

theorem pid1OnlyStartEntersMain : Receive.Pid1OnlyStartEntersMain :=
  Census.pid1OnlyStartEntersMain_of_coverage gateTransferCoverage pid1VisibleKept reachedMachineInv

theorem siteDocument : SiteEmission MachineInv .document :=
  public_site_emission (.inr rfl) pid1OnlyStartEntersMain pid1LiveFramesOwn pid1RetAlignedOwn
    reachedMachineInv pending_write_history Contracts.Wire.writeWaitDescriptorRetained_of_fds

theorem siteFail : SiteEmission MachineInv .fail :=
  public_site_emission (.inl rfl) pid1OnlyStartEntersMain pid1LiveFramesOwn pid1RetAlignedOwn
    reachedMachineInv pending_write_history Contracts.Wire.writeWaitDescriptorRetained_of_fds

theorem siteReady : SiteEmission MachineInv .ready :=
  ready_site_emission_of_frames pid1OnlyStartEntersMain pid1LiveFramesOwn pid1RetAlignedOwn
    reachedMachineInv pid1VisibleKept (ready_aes_caller_frames gateTransferCoverage reachedMachineInv pid1VisibleKept)
    pending_write_history Contracts.Wire.writeWaitDescriptorRetained_of_fds

theorem siteRequest : SiteEmission MachineInv .request :=
  Receive.siteRequestEmission pid1NotExec gateTransferCoverage pid1OnlyStartEntersMain
    Pid1Phase.reply Pid1Phase.resume pid1LiveFramesOwn pid1RetAlignedOwn pid1VisibleKept
    reachedMachineInv

theorem siteFinish : SiteEmission MachineInv .finish :=
  Receive.siteFinishEmission pid1NotExec gateTransferCoverage pid1OnlyStartEntersMain
    Pid1Phase.reply Pid1Phase.resume pid1LiveFramesOwn pid1RetAlignedOwn pid1VisibleKept
    reachedMachineInv

theorem weightsEntry : Receive.WeightsEntry :=
  Pid1Entries.weightsEntry_of_spill_all Pid1Prov.outputSpill

theorem siteWeights : SiteEmission MachineInv .weights :=
  Receive.siteWeightsEmission pid1NotExec machineStep pid1LiveFramesOwn pid1RetAlignedOwn
    pid1VisibleKept reachedMachineInv weightsEntry (Crypto.LateCalls.gcmOpen_of_frames pid1LiveFramesOwn pid1RetAlignedOwn)

theorem loadEntry : Receive.LoadEntry := Pid1Entries.loadEntry_holds
theorem loadMainStack : Receive.LoadMainStack :=
  Receive.loadMainStack_of_premises gateTransferCoverage pid1OnlyStartEntersMain
    Pid1Phase.reply Pid1Phase.resume pid1LiveFramesOwn pid1RetAlignedOwn pid1VisibleKept
    reachedMachineInv

theorem siteLoad : SiteEmission MachineInv .load :=
  Receive.siteLoadEmission pid1NotExec machineStep pid1LiveFramesOwn pid1RetAlignedOwn
    pid1VisibleKept reachedMachineInv loadEntry loadMainStack
    Crypto.p256Certificate Crypto.hkdfCertificate Crypto.aesGcmCertificate
    Crypto.LateCalls.sec1Decode (Crypto.LateCalls.ecdh_of_frames pid1LiveFramesOwn pid1RetAlignedOwn)
    (Crypto.LateCalls.publicKey_of_frames pid1LiveFramesOwn pid1RetAlignedOwn)
    Crypto.LateCalls.labeledExtract Crypto.LateCalls.labeledExpand
    (Crypto.LateCalls.gcmOpen_of_frames pid1LiveFramesOwn pid1RetAlignedOwn)

theorem reachedMachine : ∀ {h s w}, Invariant installed h s w → MachineInv s :=
  fun inv => reached_machineInv inv

/-! DEADLINES site (`Launch.deadlines_site_emission_closed`); its premises are
external PID-1 facts. -/
theorem deadlinesLiveFramesOwn : Launch.Pid1LiveFramesOwn := pid1LiveFramesOwn
theorem deadlinesRetAlignedOwn : Launch.Pid1RetAlignedOwn := pid1RetAlignedOwn
theorem deadlinesRunCensus : Launch.Pid1RunCensus := by
  intro h s u w es inputs inv mi active step
  cases Census.run_census_of_coverage gateTransferCoverage pid1VisibleKept reachedMachineInv inv mi active step with
  | ordinary row next => exact .ordinary ⟨row.task, row.current, row.df⟩ next
  | syscall task entry found phase issued => exact .syscall task entry found phase issued
theorem deadlinesNoNonRetToPrepCont : Launch.Pid1NoNonRetToPrepCont :=
  Census.pid1NoNonRetToPrepCont_of_coverage gateTransferCoverage pid1VisibleKept reachedMachineInv

theorem siteDeadlines : SiteEmission MachineInv .deadlines :=
  Launch.deadlines_site_emission_closed reachedMachine
    deadlinesLiveFramesOwn deadlinesRetAlignedOwn deadlinesRunCensus deadlinesNoNonRetToPrepCont
    (fun inv mi step => Pid1Phase.reply inv mi step)
    (fun inv mi step => Pid1Phase.resume inv mi step)

theorem network {h s w} (id : _) (event : _) (inv : Invariant installed h s w) (_mi : MachineInv s) :
    Post installed h s w (.network id event) := by
  rcases vsock_decision (p := P) s id event with reject | gap | ⟨u,es,step,view⟩
  · simp [Post, reject]
  · simp only [Post, gap]
    rfl
  · unfold Post
    rw [step]
    exact ⟨w, child_effect inv (GateContract.networkFacts inv step view)⟩

theorem engine {h s w d} (inv : Invariant installed h s w) (_mi : MachineInv s)
    (eng : engineTurn s d = true) : Post installed h s w d := by
  have facts := GateContract.engineProjection inv eng Engine.prefixConfined (fun c => pairedDescriptors c s.external)
  unfold Post
  cases hs : Engine.step P s d <;> rw [hs] at facts
  case next => exact ⟨w, child_effect inv facts⟩
  case reject => trivial
  case gap g => exact facts.elim id (fun replay => ((replay.safe Engine.prefixConfined).1 g rfl).elim)
  case brokenInvariant why => exact (facts.safe Engine.prefixConfined).2 why rfl

theorem obligations : ZdrObligations where
  productive := productive
  bootInv := bootInv
  bootMachine := bootMachine
  sockets := socketsStep
  engineSockets := engineSocketsStep
  timers := timersStep
  peerPages := peerPagesStep
  masks := masksStep
  defaultActions := defaultActionsStep
  procs := procsStep
  fds := fdsStep
  file7 := file7Step
  pid1 := pid1Step
  pid1Ctx := pid1CtxStep
  pid1Stack := pid1StackStep
  seccomp := seccompStep
  childCalls := childCallsStep
  childFds := childFdsStep
  ioctlPending := ioctlPendingStep
  stepSafe := stepSafe
  cutArrival := fun inv mi target step quiet => Cut.cut_arrival_wired inv mi target step quiet
  quietEffect := fun inv mi target step quiet cut => effect_machine_fields inv mi target step quiet cut
  siteBoot := siteBoot
  siteReadFrame := siteReadFrame
  siteAttest := siteAttest
  siteDocument := siteDocument
  siteLoad := siteLoad
  siteWeights := siteWeights
  siteReady := siteReady
  siteRequest := siteRequest
  siteFinish := siteFinish
  siteLaunch := siteLaunch
  siteDeadlines := siteDeadlines
  siteReply := siteReply
  siteFail := siteFail
  siteCleanup := siteCleanup
  network := fun id event inv mi => network id event inv mi
  engine := engine

theorem zdr : Spec.Gate.zdr := zdr_of_obligations obligations

end ProvableZdr.Gate.Proof.ZdrInstance

#print axioms ProvableZdr.Gate.Proof.ZdrInstance.zdr
