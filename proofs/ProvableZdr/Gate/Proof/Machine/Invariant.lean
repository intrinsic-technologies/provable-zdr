import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeStopped
import ProvableZdr.Gate.Proof.Machine.Extra.RandomPackets
import ProvableZdr.Gate.Proof.Machine.Extra.CredentialCompletion
import ProvableZdr.Gate.Proof.Machine.Extra.SleepCompletion
import ProvableZdr.Gate.Proof.Machine.Extra.KillPackets
import ProvableZdr.Gate.Proof.Machine.Extra.ClockPackets
import ProvableZdr.Gate.Proof.Machine.Extra.ForkPackets
import ProvableZdr.Gate.Proof.Machine.Extra.CloseReplies
import ProvableZdr.Gate.Proof.Machine.Extra.PagingReplies
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCompleted
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Machine.Cut.Arrival
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ProcessKept
import ProvableZdr.Gate.Proof.Sub.PreExec.Run
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.OverflowScan
import ProvableZdr.Gate.Proof.Machine.Quiet.RestCryptoKill
import ProvableZdr.Gate.Proof.Machine.Quiet.RestCryptoWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RestGateWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RestParentAttempts
import ProvableZdr.Gate.Proof.Machine.Quiet.RestScheduleWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMarkerControl
import ProvableZdr.Gate.Proof.Machine.Quiet.RestUncovered
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPeerPause
import ProvableZdr.Gate.Proof.Machine.Quiet.RestBeforeWait
import ProvableZdr.Gate.Proof.Machine.Quiet.RestSyscall
import ProvableZdr.Gate.Proof.Machine.Quiet.RestResponseWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RestResponseControl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem Fields.File7.step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Files.File7 u.external :=
  Fields.File7.step_reply_of_source inv inv.sourceFacts step

theorem MachineInv.file7_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    Files.File7 u.external := by
  exact Fields.File7.step_reply inv mi step

/-- `Fields.File7.step_resume` after the induction (`Invariant.sourceFacts`). -/
theorem Fields.File7.step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Files.File7 u.external :=
  Fields.File7.step_resume_of_source inv inv.sourceFacts step

theorem MachineInv.file7_step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Files.File7 u.external :=
  Fields.File7.step_resume inv mi step

theorem cut_arrival {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es) :
    CutArrival h s d u es w :=
  Cut.cut_arrival_wired inv mi target step quiet

/-- The saved entry of a credit-blocked PID-1 VSOCK sender is the scalar write syscall. -/
theorem Invariant.pid1_blocked_send_number {h s w t entry it} (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry (.socket (.vsock (.send it)))) :
    (Engine.syscallNumber entry.context).toNat = 1 :=
  inv.machineInv.pid1Ctx.blocked_send_number found phase

/-! `stepSafe` by decision (Machine/Quiet/StepSafe.lean): external reaps and triggers are proved;
the instruction attempts are the program part `runSafe`; schedules, replies and resumes are the
kernel parts. -/

/-- A live crypto invocation has a certified processor step at every remaining RAM
instruction, including the return to its caller. -/
private theorem liveCrypto_progress {h s} (live : Control.LiveCrypto h s)
    (active : Control.selected s) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  obtain ⟨_, _, _, _, _, _, _, c, _, _, r, n, path, atState⟩ := live
  have form := c.cert.covered atState active.1
  cases path with
  | next hs _ =>
    obtain ⟨u, ord, _⟩ := c.cert.advance atState active.1 form hs i
    exact ⟨u, ord.step⟩
  | last hs =>
    obtain ⟨u, ord, _⟩ := c.cert.finish atState active.1 form hs i
    exact ⟨u, ord.step⟩

open X86 X86Proofs X86.UserProcess in
/-- The exact model and guard in an ordinary census row supply a successor
before any assumption about the result of the engine step. -/
private theorem fastSite_progress {h s} (row : Census.FastEffectSite)
    (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = row.pc) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] := by
  obtain ⟨ref, found, _⟩ := m.user active
  have region := row.range
  rw [← atPC] at region
  have ready := (m.gateAt active region.1 region.2.1).ready region.2.2 i
  have text := m.fetch active row.text
  have atRip : CodeIn (codeRange s.RIP row.bytes) s := atPC ▸ text
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn atRip (refusalFree_ne_nil row.free) row.short
  obtain ⟨u, ran, _⟩ := engineStep_of_stepExact s pid1 ref i found ready
    (row.model _ _) (row.exactModel _ _) text (row.guard m active atPC i)
    (refusal_of_codeAt s row.bytes row.free encoded low)
  exact ⟨u, ran⟩

/-- Gate text still requiring a progress certificate after ordinary exact rows and
measured syscall entries have been discharged. -/
theorem runSafe.gap_gateText {h s w inputs gap} (inv : Invariant installed h s w)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (ordinary : ¬ ∃ row : Census.FastEffectSite, s.RIP = row.pc)
    (syscall : ¬ ∃ site : SyscallSites.Site, s.RIP = BitVec.ofNat 64 site.row.syscall)
    (stopped : Engine.step P s (.run inputs) = .gap gap) : gap.isEnvironment = true := by
  obtain ⟨u, ran⟩ := Census.Progress.gate inv.endpoint.refined.machine active gate inputs
  rw [ran] at stopped
  cases stopped

private def childRunSource (h : List Edge) (s : KernelState) {tid} (owner : KernelData.UserExecution s.external tid)
    (inputs : StepInputs) : Prop :=
  Extra.ChildTrack.ForkHead tid h s ∨ Extra.ChildTrack.FirstDupReturn tid h s ∨ Extra.ChildTrack.FirstDupCheck tid h s ∨
    (Extra.ChildTrack.DupDispatch tid h s ∨ Extra.ChildTrack.MarkerPrefix tid h s) ∨
    (VM.CodeInSpace Img.image s.external owner.task.space ∨ Extra.ChildTrack.ForkSwitches h s tid) ∧
      ReadyToStepAt inputs.tsc inputs.pageFaultPresent s ∧
      (Extra.ChildTrack.ordinaryArm s ∨ Extra.ChildTrack.PostBodyReady s ∨ Extra.ChildTrack.RunOperandsAt h s tid)

private theorem child_run_progress {h s w tid i} (inv : Invariant installed h s w)
    (owner : KernelData.UserExecution s.external tid) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (physical : childRunSource h s owner i) :
    ∃ u, Engine.step P s (.run i) = .next u [] := by
  have src := inv.sourceFacts
  have user := Extra.ChildTrack.user_execution_lookup owner
  have prior : Extra.ChildTrack.ForkSources h := by
    intro pre e tail cut
    obtain ⟨machine,fields⟩ := (src.past cut).1
    exact ⟨machine,fields.prefixRest.bssValid,fields.pendingFork,fields.childTrack,fields.transfers⟩
  rcases physical with first | ret | check | dispatch | ⟨fetch,ready,operands⟩
  · obtain ⟨u,_,ran,_⟩ := first.run_next other inv prior src.extra.childTrack owner gate i
    exact ⟨u,ran⟩
  · obtain ⟨image,ready,arm⟩ := ret.ordinary other inv prior owner i
    exact Extra.ChildTrack.arm_or_post_progress inv src.extra.childTrack other owner user gate image ready (.inl arm)
  · exact check.progress other inv prior owner i
  · have resources : VM.CodeInSpace Img.image s.external owner.task.space ∧ ReadyToStepAt i.tsc i.pageFaultPresent s ∧
        Extra.ChildTrack.RunOperandsAt h s tid := dispatch.elim
        (fun span => span.operands other inv prior src.extra.childTrack owner i) (fun span => span.operands other inv prior owner i)
    obtain ⟨image,ready,operands⟩ := resources
    obtain ⟨u,_,run,_⟩ := Extra.ChildTrack.prepared_run inv src.prefixMachine owner user gate image ready operands
    exact ⟨u,run⟩
  have image : VM.CodeInSpace Img.image s.external owner.task.space := by
    rcases fetch with image | suffix
    · exact image
    · apply (suffix.memory inv _ owner.task (TaskAt.lookup owner.toTaskAt)).1
      intro e mem
      obtain ⟨_,held⟩ := History.EarlierAt.mem src.past mem
      exact ⟨held.1,held.2.prefixRest.bssValid⟩
  rcases operands with arm | post | prepared
  · exact Extra.ChildTrack.arm_or_post_progress inv src.extra.childTrack other owner user gate image ready (.inl arm)
  · exact Extra.ChildTrack.arm_or_post_progress inv src.extra.childTrack other owner user gate image ready (.inr post)
  · obtain ⟨u,_,run,_⟩ := Extra.ChildTrack.prepared_run inv src.prefixMachine owner user gate image ready prepared
    exact ⟨u,run⟩

/-- The forked child's launch code, up to installation of the engine executable. -/
theorem runSafe.gap_child {h s w inputs gap} (inv : Invariant installed h s w)
    (tid : Tid) (owner : s.external.UserExecution tid) (child : tid ≠ pid1)
    (preExec : childExecutable s tid ≠ some 4) (found : s.external.userExecution? tid = some owner)
    (attempt : Attempt.run P s owner inputs = .gap gap) : gap.isEnvironment = true := by
  by_cases row : Extra.ChildTrack.MeasuredRun s inputs
  · obtain ⟨u,completed | entered⟩ := row.attempt owner
    · cases attempt.symm.trans completed
    · cases attempt.symm.trans entered
  by_cases physical : childRunSource h s owner inputs
  · obtain ⟨u,ran⟩ := child_run_progress inv owner child preExec physical
    simp [Engine.step,owner.selected,found,attempt] at ran
  exact Sub.PreExec.gap_of_runs owner attempt (Sub.PreExec.runs inv inv.sourceFacts child owner preExec)

/-- `runSafe`, case: the selected task's instruction attempt stops at a gap. -/
theorem runSafe.gap {h : List Edge} {s : KernelState} {w : Cursor} {inputs : StepInputs}
    (inv : Invariant installed h s w) (turn : engineTurn s (.run inputs) = false)
    (tid : Tid) (owner : s.external.UserExecution tid) (gap : Gap)
    (found : s.external.userExecution? tid = some owner)
    (attempt : Attempt.run P s owner inputs = .gap gap) : gap.isEnvironment = true := by
  by_cases init : tid = pid1
  · subst tid
    have active : Control.selected s := ⟨owner.selected, by
      simpa [TaskAt.lookup owner.toTaskAt] using owner.user⟩
    have stopped : Engine.step P s (.run inputs) = .gap gap := by
      simp [Engine.step, owner.selected, found, attempt]
    have impossible (success : ∃ u, Engine.step P s (.run inputs) = .next u []) : False := by
      obtain ⟨u, ran⟩ := success
      rw [ran] at stopped
      contradiction
    have m := inv.endpoint.refined.machine
    rcases m.control active with gate | crypto
    · by_cases ordinary : ∃ row : Census.FastEffectSite, s.RIP = row.pc
      · obtain ⟨row, pc⟩ := ordinary
        exact (impossible (fastSite_progress row m active pc inputs)).elim
      by_cases syscall : ∃ site : SyscallSites.Site, s.RIP = BitVec.ofNat 64 site.row.syscall
      · obtain ⟨site, pc⟩ := syscall
        obtain ⟨u, _, _, ran, _⟩ := SyscallSites.pending_entry site m active pc inputs
        exact (impossible ⟨u, ran⟩).elim
      exact runSafe.gap_gateText inv active gate ordinary syscall stopped
    · exact (impossible (liveCrypto_progress crypto active inputs)).elim
  · apply runSafe.gap_child inv tid owner init _ found attempt
    intro engine
    unfold childExecutable at engine
    simp [engineTurn, actor, owner.selected, init, engine] at turn

/-- A terminal trap in the pre-exec child is outside the ambiguous past-EOF case
and has a modeled synchronous signal. -/
theorem preExecChild_trap_signal {h s w inputs tid trap after}
    (inv : Invariant installed h s w) (child : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (owner : KernelData.UserExecution s.external tid)
    (attempt : Attempt.run P s owner inputs = .trap trap after) (ref : after.external.TaskAt tid) :
    Signal.pastEndGap after.external ref.task trap = false ∧
      ∃ sig, (if Signal.pastEndFault after.external ref.task trap then some Signal.SIGBUS
        else Signal.trapSignal trap after) = some sig := by
  by_cases row : Extra.ChildTrack.MeasuredRun s inputs
  · obtain ⟨u,completed | entered⟩ := row.attempt owner
    · cases attempt.symm.trans completed
    · cases attempt.symm.trans entered
  by_cases physical : childRunSource h s owner inputs
  · obtain ⟨u,ran⟩ := child_run_progress inv owner child gate physical
    exact Extra.ChildTrack.trap_signal_of_next owner attempt ref ran
  by_cases supported : trap.vector ∈ ([0,1,3,6,11,12,13,14,17] : List Nat) ∧
      (trap.vector = 14 → ∀ m, after.external.mappingAt? ref.task.space trap.cr2.toNat = some m →
        m.pastEnd = false ∨ after.external.pastEndMayBeMapped m = false)
  · exact Extra.ChildTrack.integer_trap supported.1 supported.2
  exact Sub.PreExec.trap_of_runs owner attempt ref (Sub.PreExec.runs inv inv.sourceFacts child owner gate)

/-- `runSafe`, case: the selected task's instruction attempt traps without a delivered signal or in PID 1. -/
theorem runSafe.trap {h : List Edge} {s : KernelState} {w : Cursor} {inputs : StepInputs}
    (inv : Invariant installed h s w) (turn : engineTurn s (.run inputs) = false)
    (tid : Tid) (owner : s.external.UserExecution tid) (trap : Trap) (after : KernelState)
    (ref : after.external.TaskAt tid) (found : s.external.userExecution? tid = some owner)
    (attempt : Attempt.run P s owner inputs = .trap trap after)
    (atTrap : after.external.taskAt? tid = some ref)
    (exceptional : tid = pid1 ∨ Signal.pastEndGap after.external ref.task trap = true ∨
      (if Signal.pastEndFault after.external ref.task trap = true then some Signal.SIGBUS
        else Signal.trapSignal trap after) = none) :
    Quiet.SafeResult (Engine.trapped P after ref trap inputs.failingFrameGrowths) := by
  by_cases init : tid = pid1
  · subst tid
    exact (Fields.Pid1.pid1NoTrap inv inv.machineInv owner trap after attempt).elim
  · have gate : childExecutable s tid ≠ some 4 := by
      intro engine
      unfold childExecutable at engine
      simp [engineTurn, actor, owner.selected, init, engine] at turn
    obtain ⟨covered, sig, signal⟩ := preExecChild_trap_signal inv init gate owner attempt ref
    rcases exceptional with parent | gap | missing
    · exact (init parent).elim
    · simp [covered] at gap
    · simp [signal] at missing

theorem runSafe : Quiet.RunSafe := by
  intro h s w inputs inv turn
  apply Quiet.run_safe_of_attempts (reached_machineInv inv) inputs
  · intro tid owner gap found attempt
    exact runSafe.gap inv turn tid owner gap found attempt
  · intro tid owner trap after ref found attempt atTrap exceptional
    exact runSafe.trap inv turn tid owner trap after ref found attempt atTrap exceptional
theorem scheduleSafe : Quiet.ScheduleSafe := by
  intro h s w tid inv _
  exact schedule_of_source tid inv inv.sourceFacts

private def directParentNumbers : List (BitVec 64) := [3, 57, 62, 228, 318]

private theorem directParentPackets {h s w tid answers} (inv : Invariant installed h s w)
    (turn : engineTurn s (.reply answers) = false) (current : s.external.current = some tid)
    (call : KernelData.PendingSyscall s.external tid)
    (covered : Engine.syscallNumber call.entry.context ∈ directParentNumbers) :
    let raw := Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P)
    (∃ stop, raw = .error stop ∧ Boot.QuietStop stop) ∨ (∃ r, replySafe.Direct tid r ∧ raw = .ok r) ∨
      ∃ r, raw = .ok r ∧ Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  dsimp only
  simp only [directParentNumbers, List.mem_cons, List.not_mem_nil, or_false] at covered
  have parent := Extra.KernelStop.pid1_of_reply_number inv.sourceFacts.machine turn current call (by
    rcases covered with close | fork | kill | clock | random <;> simp only [*] <;> decide)
  subst tid
  rcases covered with close | fork | kill | clock | random
  -- lean-x86: only fork has a returned restart code (`Clone.mayFailWith`) or an
  -- environment stop; the other packets stop on their input.
  · rw [close]
    exact (Extra.KernelStop.pid1_close_packets inv.sourceFacts answers call).elim
      (fun ⟨err, refused⟩ => .inl ⟨_, refused, .input err⟩) (fun direct => .inr (.inl direct))
  · rw [fork]
    exact Extra.KernelStop.pid1_fork_packets inv.sourceFacts answers call fork
  · rw [kill]
    exact (Extra.KernelStop.pid1_kill_packets inv inv.sourceFacts call kill answers).elim
      (fun ⟨err, refused⟩ => .inl ⟨_, refused, .input err⟩) (fun direct => .inr (.inl direct))
  · rw [clock]
    exact (Extra.KernelStop.pid1_clock_packets inv inv.sourceFacts call clock answers).elim
      (fun ⟨err, refused⟩ => .inl ⟨_, refused, .input err⟩) (fun direct => .inr (.inl direct))
  · rw [random]
    exact (Extra.KernelStop.pid1_random_packets inv inv.sourceFacts call random answers).elim
      (fun ⟨err, refused⟩ => .inl ⟨_, refused, .input err⟩) (fun direct => .inr (.inl direct))

theorem replySafe.stopped {h s w tid answers stop} (inv : Invariant installed h s w)
    (turn : engineTurn s (.reply answers) = false) (current : s.external.current = some tid)
    (ran : replySafe.HandlerResult s tid answers (.error stop)) : Boot.QuietStop stop := by
  rcases ran with syscall | ⟨task,work,child,found,phase,raw⟩
  · obtain ⟨call,pending,_,raw⟩ := syscall
    by_cases covered : Engine.syscallNumber call.entry.context ∈ directParentNumbers
    · rcases directParentPackets inv turn current call covered with
        ⟨_, refused, quiet⟩ | ⟨_, direct, done_⟩ | ⟨_, done_, _⟩
      · cases raw.symm.trans refused
        exact quiet
      · cases raw.symm.trans done_
      · cases raw.symm.trans done_
    by_cases paging : Engine.syscallNumber call.entry.context = 9
    · have parent := Extra.KernelStop.pid1_of_reply_number inv.sourceFacts.machine turn current call
        (by rw [paging]; decide)
      subst tid
      rw [paging] at raw
      exact Extra.KernelStop.paging_reply_stop inv inv.sourceFacts call pending paging raw
    by_cases pause : Engine.syscallNumber call.entry.context = 34
    · rw [pause,Extra.KernelStop.pause_handler call] at raw
      split at raw <;> cases raw
      exact .input _
    · by_cases startup : Extra.KernelStop.StartupControl call.entry
      · exact Extra.KernelStop.startup_reply_stop call inv.sourceFacts.machine.pid1.noKvm startup raw
      · have row := Extra.KernelStop.ReplyCases.classify inv.sourceFacts call turn covered paging pause
        exact Extra.KernelStop.ReplyCases.stopped Extra.KernelStop.ReplyCases.stopCases row
          inv inv.sourceFacts call pending turn rfl raw
  · cases stage : work.stage with
    | cleanup =>
      exact Extra.KernelStop.exit_cleanup_stop inv inv.sourceFacts.extra.stop
        inv.sourceFacts.machine current found phase stage raw
    | notify => exact Extra.KernelStop.exit_notify_stop inv.sourceFacts.machine child current found stage raw
    | release => exact Extra.KernelStop.exit_release_stop inv.sourceFacts.extra.stop inv.sourceFacts.machine current found stage raw

theorem replySafe.completed {h s w tid answers r} (inv : Invariant installed h s w)
    (turn : engineTurn s (.reply answers) = false) (current : s.external.current = some tid)
    (ran : replySafe.HandlerResult s tid answers (.ok r)) (ready : Files.DeliveryReady r.kernel)
    (nonrestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (needsCheck : ¬ replySafe.Direct tid r) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  rcases ran with syscall | ⟨task,work,_,found,phase,raw⟩
  · obtain ⟨call,pending,_,raw⟩ := syscall
    by_cases sleep : Engine.syscallNumber call.entry.context = 230
    · have parent := Extra.KernelStop.pid1_of_reply_number inv.sourceFacts.machine turn current call
        (by rw [sleep]; decide)
      subst tid
      exact (needsCheck (Extra.KernelStop.sleep_reply_direct inv.sourceFacts call (sleep ▸ raw))).elim
    by_cases credentials : Engine.syscallNumber call.entry.context = 117 ∨
        Engine.syscallNumber call.entry.context = 119
    · exact Extra.KernelStop.credentials_reply_safe inv.sourceFacts call credentials raw
    by_cases covered : Engine.syscallNumber call.entry.context ∈ directParentNumbers
    · rcases directParentPackets inv turn current call covered with
        ⟨_, refused, _⟩ | ⟨_, direct, done_⟩ | ⟨_, done_, safe⟩
      · cases raw.symm.trans refused
      · cases Except.ok.inj (raw.symm.trans done_)
        exact (needsCheck direct).elim
      · cases Except.ok.inj (raw.symm.trans done_)
        exact safe
    by_cases paging : Engine.syscallNumber call.entry.context = 9
    · have parent := Extra.KernelStop.pid1_of_reply_number inv.sourceFacts.machine turn current call
        (by rw [paging]; decide)
      subst tid
      rw [paging] at raw
      exact (needsCheck (Extra.KernelStop.paging_reply_direct inv inv.sourceFacts call pending paging raw)).elim
    by_cases pause : Engine.syscallNumber call.entry.context = 34
    · rw [pause,Extra.KernelStop.pause_handler call] at raw
      split at raw <;> cases raw
      apply False.elim ∘ needsCheck
      exact ⟨call.selected,.inr ⟨{call.task with phase := .blocked call.entry .pause},
        call.entry,.pause,by simp [task?_setTask],rfl⟩⟩
    · by_cases startup : Extra.KernelStop.StartupControl call.entry ∧
            call.task.signalPending = false
      · obtain ⟨_,found,_⟩ := pendingSyscall_lookup call
        obtain ⟨_,procs⟩ := inv.sourceFacts.machine.procs
        exact (needsCheck (Extra.KernelStop.startup_reply_direct call inv.sourceFacts.machine.pid1.noKvm
          startup.1 procs.tasks startup.2 (inv.sourceFacts.extra.prefixRest.noNotify _ _ found) raw)).elim
      · have row := Extra.KernelStop.ReplyCases.classify inv.sourceFacts call turn covered paging pause
        exact Extra.KernelStop.ReplyCases.completed Extra.KernelStop.ReplyCases.completionCases row
          sleep credentials inv inv.sourceFacts call pending turn rfl raw ready nonrestore needsCheck
  · exact (needsCheck (Extra.KernelStop.exit_reply_direct inv inv.sourceFacts.machine inv.sourceFacts.extra.stop
      current found phase raw)).elim

theorem replySafe : Quiet.ReplySafe := by
  intro h s w answers inv turn
  apply reply_of_source answers inv inv.sourceFacts
  · intro tid current stop _ ran _
    exact replySafe.stopped inv turn current ran
  · intro tid current r _ ran ready nonrestore check _
    exact replySafe.completed inv turn current ran ready nonrestore check

/-- Proved from the saved wait and transfer handlers. -/
theorem resumeSafe.transferStop {h s w tid task entry wait answers stop}
    (inv : Invariant installed h s w) (turn : engineTurn s (.resume tid answers) = false)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (off : s.external.current ≠ some tid)
    (transfer : CallPolicy.PipeTransferWait wait ∨ ∃ v, wait = .socket (.vsock v))
    (signal : answers.head? = some .interrupt → task.signalPending = true)
    (raw : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .error stop) :
    Boot.QuietStop stop := by
  have gate : tid = pid1 ∨ childExecutable s tid ≠ some 4 := by
    by_cases parent : tid = pid1
    · exact .inl parent
    right
    intro engine
    simp [engineTurn,actor,childExecutable,parent] at engine turn
    simp_all
  by_cases writer : ∃ file bs n done, Extra.KernelStop.PipeWriter file wait bs n done
  · obtain ⟨file,bs,n,done,kind⟩ := writer
    exact Extra.KernelStop.pipe_writer_stop inv.sourceFacts.machine inv.sourceFacts.extra.stop inv.sourceFacts.extra.pipesInside found blocked gate kind raw
  have parent : tid = pid1 := by
    apply Classical.byContradiction
    intro child
    rcases Extra.ChildTrack.childWait_of_blocked inv.sourceFacts.extra.childTrack
      inv.endpoint.refined.lifetime.domain child (gate.resolve_left child) found blocked with ⟨_,rfl⟩ | ⟨_,file,addr,n,done,rfl⟩
    · rcases transfer with pipe | ⟨_,eq⟩ <;> contradiction
    · exact writer ⟨_,_,_,_,.scalar addr n done⟩
  subst tid
  have normal : answers.head? ≠ some .interrupt := by
    intro head
    have pending := signal head
    rw [inv.endpoint.pid1Quiet.not_pending found] at pending
    contradiction
  rcases transfer with pipe | ⟨v,rfl⟩
  · have read : ∃ file bs n, Extra.KernelStop.PipeReadWait file wait bs n := by
      cases wait <;> first
        | exact ⟨_,_,_,.scalar ..⟩
        | exact ⟨_,_,_,.vector ..⟩
        | exact (writer ⟨_,_,_,_,.scalar ..⟩).elim
        | exact (writer ⟨_,_,_,_,.vector ..⟩).elim
        | cases pipe
    obtain ⟨file,bs,n,kind⟩ := read
    exact Extra.KernelStop.pipe_read_resume_stop inv inv.sourceFacts.machine inv.sourceFacts.extra.stop found blocked off kind raw
  · cases v with
    | connect file => exact Extra.KernelStop.connect_stop_of_field inv inv.sourceFacts.extra.stop found blocked off normal raw
    | receive it => exact Extra.KernelStop.vsock_receive_stop inv inv.sourceFacts.machine inv.sourceFacts.extra.stop found blocked normal raw
    | send it => exact Extra.KernelStop.vsock_send_stop inv.sourceFacts.machine inv.sourceFacts.extra.stop found blocked normal raw

/-- Proved from the saved wait operands. -/
theorem resumeSafe.wait4Stop {h s w task entry target addr usage answers stop}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.child target addr usage)) (off : s.external.current ≠ some pid1)
    (normal : answers.head? ≠ some .interrupt)
    (noLive : ¬ ∃ (child : Tid) (proc : LinuxUser.Process), target = .pid child ∧
      s.external.process? child.toProcessId = some proc ∧ proc.parentThread = some pid1 ∧ proc.exitStatus = none)
    (raw : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .error stop) :
    Boot.QuietStop stop := by
  exact Extra.KernelStop.wait_stop_of_field inv inv.sourceFacts.machine inv.sourceFacts.extra.stop
    found blocked off normal noLive raw

/-- `resumeSafe`, case: resuming a blocked, non-current task whose syscall resumption stops. -/
theorem resumeSafe.stopped {h : List Edge} {s : KernelState} {w : Cursor} {tid : Tid}
    {answers : List Syscalls.Answer} (inv : Invariant installed h s w)
    (turn : engineTurn s (.resume tid answers) = false) (task : LinuxUser.Task) (entry : SyscallEntry)
    (wait : Wait) (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (off : s.external.current ≠ some tid) (pause : tid = pid1 → wait ≠ .pause) (stop : Syscalls.Stop)
    (raw : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .error stop)
    (reached : Engine.step P s (.resume tid answers) = .ofStop .unsupportedForm stop) :
    Quiet.SafeResult (.ofStop .unsupportedForm stop) := by
  apply resumeStopped_of_source inv inv.sourceFacts turn task entry wait found blocked off pause stop raw reached
  · intro _ _ _ _ transfer signal stopped
    exact resumeSafe.transferStop inv turn found blocked off transfer signal stopped
  · intro child addr usage eq shape
    subst tid
    subst wait
    intro _ normal zombie status group _ published stopped
    apply resumeSafe.wait4Stop inv found blocked off normal _ stopped
    rintro ⟨other, p, same, hit, _, live⟩
    cases same
    cases Option.some.inj (group.symm.trans hit)
    rw [published] at live
    contradiction

theorem resumeSafe : Quiet.ResumeSafe := by
  intro h s w tid answers inv turn
  apply Quiet.resume_safe_of_stops (reached_machineInv inv)
  intro task entry wait found blocked off pause stop raw reached
  exact resumeSafe.stopped inv turn task entry wait found blocked off pause stop raw reached

theorem stepSafe : ∀ {h s d}, NetworkDecision d = false → engineTurn s d = false →
    StepSafe h s d :=
  Quiet.stepSafe_of_parts runSafe scheduleSafe replySafe resumeSafe reached_machineInv

/-- The session facts of one quiet edge that are not projections of edge safety or of silence:
overflow cleanup at the successor, the fork and open clauses of the ordering after an earlier
overflow, and the five `Refinement` fields at `w`. -/
structure QuietSessionRest (h : List Edge) (w : Cursor) (e : Edge) : Prop where
  overflow : OverflowCleanup installed (h ++ [e]) e.after
  noFork : OverflowSeen h → ∀ c, e.call = some c → c.nr ≠ 57
  pipes : OverflowSeen h → ∀ c, e.call = some c → c.tid = pid1 → c.nr = 2 →
    c.args.arg2 = 0x80201 → NoGatePipes e.before
  refined : Refinement installed (h ++ [e]) e.after w

/-- REPLACES `quietSessionRest_uncovered`: session refinements on an uncovered quiet
task decision after boot. The source observer gives the parent response and live-child
drain clauses of attempt refinement. A peer instruction preserves the parent's control
through isolation of its pages. Scheduling and peer responses preserve the wire.
Every measured PID-1 syscall instruction gives the full successor refinement.
Certified crypto instructions preserve the wire and occur without an outstanding child.
The write census protects the scalar on ordinary gate instructions away from the wire cuts.
The remaining wire cases enter a protocol cut or may write a scalar the monitor still requires.
Child retries preserve machine control, including a fatal marker-write retry.
Other task clauses concern machine control on parent instructions and peer replies. Restoring a captured
instruction reuses its guard unless a parked reply changed the parent's memory.
The processor controls on switch-in and the selected parent's kill context remain. The child window
on a parent instruction remains to check after a failed wait for the outstanding child.

Overflow cleanup uses the source archive separately. Every scan exit uses agreement
of the physical descriptors with the ledger of that history. A later reply or resume
uses backing reconstructed at its own source. -/
theorem quietSessionRest_uncovered {h s w d u es} (invariant : Invariant installed h s w)
    (source : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (cut : CutArrival h s d u es w)
    (prior : QuietCore.PriorQuiet h) (hist : h ≠ []) (uncovered : ¬ GateCase.Covered h s d)
    (parked : d = .schedule pid1 → s.external.current ≠ some pid1) (kpc : CurrentKernelPc s) :
    (TaskDecision d = true →
      ((∀ tid, d = .schedule tid → QuietRest.SwitchIn s d) →
        WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w) ∧
      (((∃ a, d = .reply a) ∨ ∃ tid a, d = .resume tid a) → ¬ QuietRest.PeerDecision s d →
        AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩]))) ∧
      (QuietRest.PeerDecision s d → QuietRest.LiveDrains h ⟨s,d,u,es⟩) ∧
      ((∀ tid, d ≠ .schedule tid) → Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u) ∧
      (QuietRest.SwitchIn s d → Control.selected u → VM.SyscallSetup u ∧
        (Control.GateInstruction u ∨ Control.LiveCrypto (h ++ [⟨s,d,u,es⟩]) u)) ∧
      (CallSetup.parentInstruction ⟨s,d,u,es⟩ ≠ none →
        KillCut installed (h ++ [⟨s,d,u,es⟩]) u ∧ ChildLifetime (h ++ [⟨s,d,u,es⟩]) u)) ∧
    QuietRest.KillTargetRowKept ∧
    QuietPid1.ClockEntryCut := by
  have kept : QuietRest.KillTargetRowKept := by
    intro h' s' w' d' u' es' tid inv mi accepted idle noWait child present
    exact KfSigkill.processKept inv inv.sourceFacts mi accepted idle noWait child present
  by_cases measured : (∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ CallSetup.syscallPCs) ∨
      ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 ∧ (siteAt h s).writes ∧ c.nr = 1
  · have ref : Refinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
      rcases measured with ⟨i,rfl,sel,site⟩ | ⟨c,call,pid,writes,nr⟩
      · exact QuietRest.refined_syscall invariant target sel site hist step cut
      · exact (QuietRest.write_effect invariant source hist step quiet call pid writes nr).endpoint.refined
    exact ⟨fun _ => ⟨fun _ => ref.wire (by simp),fun _ _ => ref.attempts,
      fun _ => QuietRest.live_drains_of_active invariant
        (fun _ _ _ active row child live => QuietRest.active_live_drains invariant quiet active row child live),
      fun _ => ref.machine,fun _ sel => ⟨ref.machine.syscall sel,ref.machine.control sel⟩,
      fun _ => ⟨ref.kill,ref.lifetime⟩⟩,kept,@Pid1Prov.prepClockEntry_of_source⟩
  suffices decision :
      TaskDecision d = true →
        ((∃ i, d = .run i ∧ s.external.current = some pid1) → Control.GateInstruction s →
          (¬ QuietRest.outsideWire u.RIP.toNat ∨
            (QuietRest.retainsScalar (h ++ [⟨s,d,u,es⟩]) u ∧
              s.RIP ∈ QuietRest.scalarStorePCs ∧ u.external ≠ s.external)) →
          WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w) ∧
        ((∀ tid, d ≠ .schedule tid) → (∀ i, d = .run i → s.external.current = some pid1) →
          (∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1) →
          (∀ tid a, d ≠ .resume tid a) →
          Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u) ∧
        (QuietRest.SwitchIn s d → Control.selected u →
          (QuietRest.EngineCoreGap h → VM.ProcessorReady u ∧ VM.SyscallSetup u) ∧
          (∀ old, QuietRest.CapturedGateAt h s u old →
            QuietRest.ParkedReplyChange h old (Machine.ThreadContext.capture u) → QuietRest.SwitchInLocation u)) ∧
        (CallSetup.parentInstruction ⟨s,d,u,es⟩ ≠ none → Control.GateInstruction s → Control.selected u →
          QuietRest.KillCtx (h ++ [⟨s,d,u,es⟩]) u (Machine.ThreadContext.capture u) ∧
          (∀ tid, outstandingChild h = some tid → s.external.task? tid = none →
            Sub.MTruncate.FailedOn h tid → ChildWindow u.RIP.toNat)) by
    refine ⟨?_, kept, @Pid1Prov.prepClockEntry_of_source⟩
    intro task
    obtain ⟨wire, machine, switchIn, visible⟩ := decision task
    have restored (sw : QuietRest.SwitchIn s d) (sel : Control.selected u) :
        VM.SyscallSetup u ∧ (Control.GateInstruction u ∨ Control.LiveCrypto (h ++ [⟨s,d,u,es⟩]) u) := by
      obtain ⟨engine, guards⟩ := switchIn sw sel
      obtain ⟨rfl, off⟩ := sw
      have ready : VM.ProcessorReady u ∧ VM.SyscallSetup u := by
        by_cases unavailable : QuietRest.EngineCoreGap h
        · exact engine unavailable
        · exact QuietRest.schedule_ready_of_history invariant source step unavailable
      obtain ⟨cpu, setup⟩ := ready
      refine ⟨setup, .inl ?_⟩
      rcases QuietRest.switchIn_origin invariant source off step with ⟨old, saved⟩ | ret
      · apply QuietRest.switchIn_captured_gate source.machine off step saved cpu
        refine ⟨?_, QuietRest.switchIn_repeat invariant source step sel saved⟩
        by_cases changed : QuietRest.ParkedReplyChange h old (Machine.ThreadContext.capture u)
        · exact guards old saved changed
        · exact QuietRest.switchIn_location invariant source Engine.prefixConfined step sel saved changed
      · exact QuietRest.ordinary_ret_instruction target sel ret
          (QuietRest.switchIn_return_ready invariant source off step ret cpu)
    refine ⟨?_, QuietRest.attempts_parent_response invariant source.machine step quiet,
      fun _ => QuietRest.live_drains_of_active invariant
      (fun _ _ _ active row child live => QuietRest.active_live_drains invariant quiet active row child live),
      ?_, restored, ?_⟩
    case refine_3 =>
      intro parent
      apply QuietRest.parent_fields invariant source target step quiet parent
      obtain ⟨pc, found⟩ := Option.ne_none_iff_exists'.mp parent
      obtain ⟨i, decision, selected, _⟩ := CallSetup.parentInstruction_source found
      change d = .run i at decision
      subst d
      rcases invariant.endpoint.refined.machine.control selected with gate | live
      · intro after
        obtain ⟨kill, gone⟩ := visible parent gate after
        refine ⟨kill, ?_⟩
        intro tracked
        obtain ⟨tid, atChild⟩ := Option.ne_none_iff_exists'.mp tracked
        cases row : s.external.task? tid with
        | none =>
          by_cases failed : Sub.MTruncate.FailedOn h tid
          · exact gone tid atChild row failed
          · exact QuietRest.window_before_failed_wait invariant source ⟨atChild,failed⟩ selected step after
        | some t => exact QuietRest.window_task_run invariant source atChild row selected step after
      · exact fun _ => QuietRest.crypto_visible invariant live selected step
    · intro _
      cases d with
      | schedule t => exact QuietRest.wire_schedule_of_history invariant source hist step quiet
      | run i =>
        by_cases on : s.external.current = some pid1
        · have selected := run_selected on step
          rcases invariant.endpoint.refined.machine.control selected with gate | live
          · by_cases outside : QuietRest.outsideWire u.RIP.toNat
            · have ordinary : s.RIP ∉ CallSetup.syscallPCs := fun site =>
                measured (.inl ⟨i, rfl, selected, site⟩)
              by_cases safe : ¬QuietRest.retainsScalar (h ++ [⟨s,.run i,u,es⟩]) u ∨
                  u.external = s.external ∨ s.RIP ∉ QuietRest.scalarStorePCs
              · exact QuietRest.wire_gate_away invariant source hist gate selected step quiet ordinary outside safe
              · simp only [not_or, Classical.not_not] at safe
                exact wire ⟨i,rfl,on⟩ gate (.inr ⟨safe.1, safe.2.2, safe.2.1⟩)
            · exact wire ⟨i,rfl,on⟩ gate (.inl outside)
          · exact QuietRest.wire_crypto invariant source hist live selected step quiet
        · exact QuietRest.wire_peer_run invariant source hist on step quiet
      | reply a => exact QuietRest.wire_response invariant source kpc hist step quiet (.inl ⟨a,rfl⟩)
      | resume t a => exact QuietRest.wire_response invariant source kpc hist step quiet (.inr ⟨t,a,rfl⟩)
      | _ => cases task
    · intro notSchedule
      have close (noRetry : ∀ tid a, d ≠ .resume tid a)
          (ownRun : ∀ i, d = .run i → s.external.current = some pid1) :
          Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
        by_cases own : ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1
        · obtain ⟨c,call,pid⟩ := own
          exact QuietRest.machine_response invariant source target kpc step call pid
        · exact machine notSchedule ownRun (fun c call pid => own ⟨c,call,pid⟩) noRetry
      cases d with
      | run i =>
        by_cases on : s.external.current = some pid1
        · exact close (fun _ _ eq => by cases eq) (fun _ _ => on)
        · exact QuietRest.machine_peer_run invariant source on step quiet
      | resume tid answers =>
        by_cases child : tid ≠ pid1
        · exact QuietRest.machine_peer_retry invariant source Engine.prefixConfined child step quiet
            (QuietRest.machine_marker_retry invariant source Engine.prefixConfined child step quiet)
        · obtain rfl := Classical.not_not.mp child
          obtain ⟨_, _, _, found, blocked, _⟩ := Files.resumed_blocked_task step
          have observed : ∃ c, (Edge.mk s (.resume pid1 answers) u es).call = some c ∧ c.tid = pid1 := by
            simp [Edge.call, found, blocked, bind, Option.bind]
          obtain ⟨c, call, pid⟩ := observed
          exact QuietRest.machine_response invariant source target kpc step call pid
      | _ => exact close (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)
  intro task
  have e : QuietRest.UncoveredTask h s w d u es :=
    ⟨invariant, source, target, step, quiet, cut, prior, hist, uncovered, parked, kpc, task, measured⟩
  exact ⟨e.parentWire, e.machineControl, fun sw sel => ⟨e.engineControl sw sel, e.parkedGuard sw sel⟩,
    fun ins gate sel => ⟨e.parentKill ins gate sel, e.failedWaitWindow ins gate sel⟩⟩

/-- REPLACES `quietSessionFacts` (itself replacing `effect_machine_fields`), with the socket count
(`QuietCount.count`), the edge safety (`effect_edge_facts`) and the stream clause of the ordering
after an earlier overflow (silence) now proved: what remains of one quiet edge's session facts.
Why true: a quiet edge keeps the wire and the monitor (`NoEmission`), so overflow cleanup follows
from the source `OverflowCleanup` once the edge is not itself a deadline overflow (the monitor
would leave the read phase) together with the cleanup PCs keeping PID 1's pipe-free table;
`noFork` and `pipes` are the archived deadline row's ordering at a quiet edge; and the five
`Refinement` fields at `w` come from the cut (`MachineCuts` at the target) and the measured rows
of the edge, with the session preparation component (`InvariantExtra.session`) at the header-read
arrival. The old leaf's statement implies this one (`Checks/invariant-extra.lean`). -/
theorem quietSessionRest {h s w d u es} (invariant : Invariant installed h s w)
    (source : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (cut : CutArrival h s d u es w)
    (prior : QuietCore.PriorQuiet h) : QuietSessionRest h w ⟨s,d,u,es⟩ := by
  have of_quiet (known : GateCase.Quiet h s w d) : QuietSessionRest h w ⟨s,d,u,es⟩ := by
    unfold GateCase.Quiet at known
    rw [step] at known
    exact ⟨known.1.endpoint.overflow, fun seen => (known.1.overflow seen).1,
      fun seen => (known.1.overflow seen).2.1, known.1.endpoint.refined⟩
  by_cases hist : h = []
  · subst hist
    exact of_quiet (Boot.initial_quiet invariant d)
  by_cases covered : GateCase.Covered h s d
  · exact of_quiet (GateCase.quiet_of_covered invariant covered)
  by_cases reselect : d = .schedule pid1 ∧ s.external.current = some pid1
  · obtain ⟨rfl, cur⟩ := reselect
    exact of_quiet (QuietRest.reselect_quiet invariant source.machine hist cur step)
  · have census : Pid1Phase.Pid1RunCensus :=
      Census.run_census_of_coverage Coverage.gateTransferCoverage_local
        Receive.pid1VisibleKept_closed (fun i => reached_machineInv i)
    have kpc := QuietPid1.current_kernel_pc_of census (fun i => reached_machineInv i) invariant
    obtain ⟨tasks, rows, entryCut⟩ :=
      quietSessionRest_uncovered invariant source target step quiet cut prior hist covered
        (fun eq cur => reselect ⟨eq, cur⟩) kpc
    have arrival := QuietPid1.cleanup_arrival_noPipes_of_history census
      Sub.Pid1FdSources.cleanupEntryNoPipes invariant source kpc step
    have fresh := QuietPid1.fresh_not_overflow entryCut (d := d) (u := u) (es := es) invariant source
    have refined : Refinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
      obtain ⟨_, facts⟩ := source.machine.procs
      cases d with
      | network id event => exact QuietRest.network_refined invariant source.machine step
      | trigger id answers =>
        rw [VM.engine_trigger_unarmed id answers source.machine.timers.unarmed] at step
        contradiction
      | externalPipeEnd _ => external_pipe_end
      | reapExternal pid =>
        rw [reapExternal_rejected facts.parents source.machine.pid1.pid1Process] at step
        contradiction
      | schedule tid =>
        obtain ⟨wire, _, live, _, active, own⟩ := tasks rfl
        have attempts : AttemptRefinement installed (history (h ++ [⟨s,.schedule tid,u,es⟩])) := by
          by_cases parent : tid = pid1
          · subst parent
            exact QuietRest.attempts_schedule_pid1 invariant source.machine step quiet
          · exact QuietRest.attempts_schedule invariant source.machine step quiet (live parent)
        exact ⟨fun _ => QuietRest.wire_schedule invariant source.machine hist step quiet
            (fun switch => wire (fun _ _ => switch)),
          attempts,
          QuietRest.machine_schedule invariant source.machine step quiet active,
          QuietRest.kill_of_residue rows invariant source target step quiet
            (fun ran => (own ran).1),
          QuietRest.lifetime_of_residue invariant source step quiet rfl (fun ran => (own ran).2)⟩
      | run i =>
        obtain ⟨wire, _, live, machine, _, own⟩ := tasks rfl
        have attempts : AttemptRefinement installed (history (h ++ [⟨s,.run i,u,es⟩])) := by
          by_cases parent : s.external.current = some pid1
          · exact QuietRest.attempts_run_pid1 invariant source.machine parent step quiet
          · exact QuietRest.attempts_run invariant source.machine step quiet (live parent)
        exact ⟨fun _ => wire (fun _ eq => by cases eq),
          attempts,
          machine (fun _ eq => by cases eq),
          QuietRest.kill_of_residue rows invariant source target step quiet
            (fun ran => (own ran).1),
          QuietRest.lifetime_of_residue invariant source step quiet rfl (fun ran => (own ran).2)⟩
      | reply a =>
        obtain ⟨wire, attempts, live, machine, _, own⟩ := tasks rfl
        have attempts : AttemptRefinement installed (history (h ++ [⟨s,.reply a,u,es⟩])) := by
          by_cases parent : s.external.current = some pid1
          · exact attempts (.inl ⟨a, rfl⟩) (fun peer => peer parent)
          · exact QuietRest.attempts_reply_peer invariant source.machine parent step quiet
              (live parent)
        exact ⟨fun _ => wire (fun _ eq => by cases eq), attempts,
          machine (fun _ eq => by cases eq),
          QuietRest.kill_of_residue rows invariant source target step quiet
            (fun ran => (own ran).1),
          QuietRest.lifetime_of_residue invariant source step quiet rfl (fun ran => (own ran).2)⟩
      | resume t a =>
        obtain ⟨wire, attempts, live, machine, _, own⟩ := tasks rfl
        have attempts : AttemptRefinement installed (history (h ++ [⟨s,.resume t a,u,es⟩])) := by
          by_cases parent : t = pid1
          · exact attempts (.inr ⟨t, a, rfl⟩) (fun peer => peer parent)
          · exact QuietRest.attempts_resume_peer invariant source.machine parent step quiet
              (live parent)
        exact ⟨fun _ => wire (fun _ eq => by cases eq), attempts,
          machine (fun _ eq => by cases eq),
          QuietRest.kill_of_residue rows invariant source target step quiet
            (fun ran => (own ran).1),
          QuietRest.lifetime_of_residue invariant source step quiet rfl (fun ran => (own ran).2)⟩
    refine ⟨QuietRest.overflow_of_quiet invariant source.machine step quiet fresh
        (fun _ kind calls empty => QuietRest.replies_of_history invariant source.machine
          source.prefixMachine step kind calls empty) arrival,
      QuietRest.no_fork invariant source.machine step quiet, ?_, refined⟩
    intro seen c call who nr flags
    exact QuietRest.pipes_of_returned invariant quiet seen c call who nr flags
      (QuietRest.open_returned source.machine step
        (fun _ _ _ found phase => source.extra.stop.pid1_open_not_blocked found phase) call who nr)

/-- The session facts of one quiet edge at the source cursor, from the source tuple
(`SourceFacts`), the target `MachineInv`, the cut and the quiet facts of the strictly earlier
edges (`QuietCore.PriorQuiet`): edge safety is `effect_edge_facts`, the socket count is kept by
silence (`QuietCount.count`), a silent edge emits no stream, and the rest is `quietSessionRest`. -/
theorem quietSessionFacts {h s w d u es} (invariant : Invariant installed h s w)
    (source : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (cut : CutArrival h s d u es w)
    (prior : QuietCore.PriorQuiet h) : SessionStepFacts h w ⟨s,d,u,es⟩ := by
  have rest := quietSessionRest invariant source target step quiet cut prior
  refine ⟨effect_edge_facts invariant source.machine target step,
    QuietCount.count invariant.endpoint.channels.count quiet, rest.overflow,
    fun seen => ⟨rest.noFork seen, rest.pipes seen, ?_⟩, rest.refined⟩
  intro id bytes mem
  have silent : es.filterMap installed.vsock.output = [] := quiet.1
  change SocketOp.stream id bytes ∈ es.filterMap installed.vsock.output at mem
  rw [silent] at mem
  cases mem

/-- The edge facts and endpoint machine fields needed by a quiet effect: `QuietCore.
quietEffectOfCore` applied to the per-edge `quietSessionFacts` at each edge's own source tuple. -/
theorem effect_machine_fields {h s w d u es}
    (invariant : Invariant installed h s w) (source : MachineInv s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (cut : CutArrival h s d u es w) :
    Effect installed h w ⟨s,d,u,es⟩ w ∧
      planned installed (h ++ [⟨s,d,u,es⟩]) w = planned installed h w ∧
      (installed.nsm.observe ⟨s,d,u,es⟩).1 = [] :=
  QuietCore.quietEffectOfCore
    (by
      intro h e prior w inv _ target step quiet cut
      obtain ⟨s, d, u, es⟩ := e
      exact quietSessionFacts inv inv.sourceFacts target step quiet cut prior)
    invariant source target step quiet cut

end ProvableZdr.Gate.Proof
