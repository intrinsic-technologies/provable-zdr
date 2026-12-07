import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackSchedule
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackFork
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackEngine
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExitStage
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackPost
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackPause
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackRetired

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Concrete kernel decisions whose child-track step follows from the
physical task rows and the history at the source. -/
inductive StepCase (h : List Edge) (s u : KernelState) (es : List Event) : Decision → Prop where
  | noChild {d} : outstandingChild (h ++ [⟨s,d,u,es⟩]) = none → StepCase h s u es d
  | retired {d tid} : (∀ i, d ≠ .run i) → outstandingChild (h ++ [⟨s,d,u,es⟩]) = some tid →
      u.external.task? tid = none → StepCase h s u es d
  | network (id event) : StepCase h s u es (.network id event)
  | current {tid} : s.external.current = some tid → StepCase h s u es (.schedule tid)
  | parked {d} : QuietParkedSwitch s d → StepCase h s u es d
  | firstRun {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → childExecutable s tid ≠ some 4 →
      ForkHead tid h s → StepCase h s u es (.run i)
  | dupReturn {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → childExecutable s tid ≠ some 4 → FirstDupReturn tid h s → StepCase h s u es (.run i)
  | dupCheck {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → childExecutable s tid ≠ some 4 → FirstDupCheck tid h s → StepCase h s u es (.run i)
  | dupDispatch {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → childExecutable s tid ≠ some 4 → DupDispatch tid h s → StepCase h s u es (.run i)
  | markerRun {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → childExecutable s tid ≠ some 4 → MarkerPrefix tid h s → StepCase h s u es (.run i)
  | forkSwitchRun {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → s.external.userExecution? tid = some ref → childExecutable s tid ≠ some 4 →
      ForkSwitches h s tid → ReadyToStepAt i.tsc i.pageFaultPresent s →
      (ordinaryArm s ∨ PostBodyReady s ∨ RunOperandsAt h s tid) → StepCase h s u es (.run i)
  | trapped {tid fault mid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → s.external.userExecution? tid = some ref → Attempt.run P s ref i = .trap fault mid → StepCase h s u es (.run i)
  | prepared {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → s.external.userExecution? tid = some ref → childExecutable s tid ≠ some 4 →
      VM.CodeInSpace Img.image s.external ref.task.space → ReadyToStepAt i.tsc i.pageFaultPresent s →
      RunOperandsAt h s tid → StepCase h s u es (.run i)
  | arm {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → s.external.userExecution? tid = some ref → childExecutable s tid ≠ some 4 →
      VM.CodeInSpace Img.image s.external ref.task.space → ReadyToStepAt i.tsc i.pageFaultPresent s →
      ordinaryArm s → StepCase h s u es (.run i)
  | postBody {tid} (i : StepInputs) (ref : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → s.external.userExecution? tid = some ref → childExecutable s tid ≠ some 4 →
      VM.CodeInSpace Img.image s.external ref.task.space → ReadyToStepAt i.tsc i.pageFaultPresent s →
      PostBodyReady s → StepCase h s u es (.run i)
  | parentFork {answers} (call : KernelData.PendingSyscall s.external pid1) :
      s.external.pendingSyscall? pid1 = some call → Engine.syscallNumber call.entry.context = 57 →
      (∀ args n, (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some n⟩ →
        0 < n → ∃ p, MonitorAtFork h p ∧ DescriptorsAtFork s p ∧ FilledAtFork s p ∧ RootCwd s pid1) →
      StepCase h s u es (.reply answers)
  | childReply {tid answers} (call : KernelData.PendingSyscall s.external tid) :
      tid ≠ pid1 → s.external.pendingSyscall? tid = some call →
      Engine.syscallNumber call.entry.context ∈ ([33,117,119,34] : List (BitVec 64)) →
      StepCase h s u es (.reply answers)
  | exitStage {tid task work answers} : tid ≠ pid1 → s.external.current = some tid →
      s.external.task? tid = some task → task.phase = .exiting work →
      (∃ ph, ExitPhase ph ∧ RecordedPhase h s tid ph) → StepCase h s u es (.reply answers)
  | exec {tid answers} : executed ⟨s,.reply answers,u,es⟩ tid = true →
      Outside u tid → StepCase h s u es (.reply answers)
  | engineRun {tid} (i : StepInputs) (owner : KernelData.UserExecution s.external tid) :
      tid ≠ pid1 → childExecutable s tid = some 4 → StepCase h s u es (.run i)
  | enginePeerRun {tid} (i : StepInputs) : RecordedPhase h s tid .engine →
      (Control.selected s → s.RIP.toNat = 0x400b56 → outstandingChild h = none) → StepCase h s u es (.run i)
  | engineSchedule {tid} (picked : Tid) : RecordedPhase h s tid .engine → StepCase h s u es (.schedule picked)
  | engineResume {tid} (retry : Tid) (answers) : RecordedPhase h s tid .engine → StepCase h s u es (.resume retry answers)
  | engineReply {tid caller answers} (call : KernelData.PendingSyscall s.external caller) :
      RecordedPhase h s tid .engine → s.external.pendingSyscall? caller = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers → StepCase h s u es (.reply answers)
  | engineExit {tid answers} (call : KernelData.PendingSyscall s.external tid) :
      tid ≠ pid1 → RecordedPhase h s tid .engine → s.external.pendingSyscall? tid = some call →
      Engine.syscallNumber call.entry.context = 231 → StepCase h s u es (.reply answers)
  | reporterExit {tid answers} (call : KernelData.PendingSyscall s.external tid) :
      tid ≠ pid1 → childExecutable s tid ≠ some 4 → s.external.pendingSyscall? tid = some call →
      Engine.syscallNumber call.entry.context = 231 → StepCase h s u es (.reply answers)
  | limitReply {tid answers} (call : KernelData.PendingSyscall s.external tid) :
      tid ≠ pid1 → s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 302 →
      (Engine.syscallArguments call.entry.context).arg4 = 0 →
      ((Engine.syscallArguments call.entry.context).arg3 ≠ 0 →
        VM.AccessOk s.external .read (Engine.syscallArguments call.entry.context).arg3.toNat 16) →
      StepCase h s u es (.reply answers)
  | pauseResume {tid task entry answers} : tid ≠ pid1 → childExecutable s tid ≠ some 4 →
      s.external.task? tid = some task → task.phase = .blocked entry .pause → StepCase h s u es (.resume tid answers)
  | trigger (id answers) : StepCase h s u es (.trigger id answers)
  | reap (pid) : StepCase h s u es (.reapExternal pid)

theorem step_of_case {h s w u es d} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (pastFork : ForkSources h) (source : PendingForkAt s) (mapping : ParentBssValid s.external)
    (step : Engine.step P s d = .next u es) (branch : StepCase h s u es d) :
    ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u := by
  cases branch with
  | noChild none => exact of_no_child none
  | retired nonrun tracked absent =>
    exact track_retired inv mi old step tracked absent (headerNoChild_step_of_run inv mi machines past old.1
      (fun i eq => (nonrun i eq).elim) step)
  | network => exact track_network old step
  | current picked => exact track_current_schedule old picked step
  | parked switch => exact track_parked_switch inv mi machines past old switch step
  | firstRun i ref other gate span =>
    obtain ⟨v,ph,run,record⟩ := span.run_next other inv pastFork old ref gate i
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    exact record.childTrack (headerNoChild_step_of_run inv mi machines past old.1
      (fun _ _ on => (other (Option.some.inj (ref.selected.symm.trans on.1))).elim) step)
  | dupReturn i ref other gate span =>
    obtain ⟨image,ready,arm⟩ := span.ordinary other inv pastFork ref i
    exact track_ordinary_arm inv mi machines past old other ref (user_execution_lookup ref) gate image ready arm step
  | dupCheck i ref other gate span =>
    obtain ⟨v,ph,run,record⟩ := span.run_next other inv pastFork old ref gate i
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    exact record.childTrack (headerNoChild_step_of_run inv mi machines past old.1
      (fun _ _ on => (other (Option.some.inj (ref.selected.symm.trans on.1))).elim) step)
  | dupDispatch i ref other gate span =>
    obtain ⟨image,ready,operands⟩ := span.operands other inv pastFork old ref i
    exact track_prepared_run inv mi machines past old ref other (user_execution_lookup ref) gate image ready operands step
  | markerRun i ref other gate span =>
    obtain ⟨image,ready,operands⟩ := span.operands other inv pastFork ref i
    exact track_prepared_run inv mi machines past old ref other (user_execution_lookup ref) gate image ready operands step
  | forkSwitchRun i ref other user gate suffix ready positions =>
    have memory := suffix.memory inv (fun e mem => by
      obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem
      obtain ⟨m,bss,_⟩ := pastFork cut
      exact ⟨m,bss⟩)
    have image := (memory ref.task (TaskAt.lookup ref.toTaskAt)).1
    rcases positions with arm | post | facts
    · exact track_ordinary_arm inv mi machines past old other ref user gate image ready arm step
    · exact track_post_body inv mi machines past old other ref user gate image ready post step
    · exact track_prepared_run inv mi machines past old ref other user gate image ready facts step
  | trapped i ref other user ran => exact track_child_trap inv mi machines past old other ref user ran step
  | prepared i ref other user gate image ready operands =>
    exact track_prepared_run inv mi machines past old ref other user gate image ready operands step
  | arm i ref other user gate image ready ordinary =>
    exact track_ordinary_arm inv mi machines past old other ref user gate image ready ordinary step
  | postBody i ref other user gate image ready body =>
    exact track_post_body inv mi machines past old other ref user gate image ready body step
  | parentFork call pending number prepared =>
    exact track_fork_reply inv mi machines past old source mapping pending number step prepared
  | childReply call other pending number => exact track_setup_reply inv mi machines past old other pending number step
  | exitStage other current found phase recorded =>
    obtain ⟨_,cause,record⟩ := recorded
    exact (record_exit_stage mi other cause record current found phase step).childTrack
      (headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step)
  | exec hit outside =>
    exact (record_exec_reply inv mi old hit outside step).childTrack
      (headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step)
  | engineRun i owner other image => exact track_engine_run inv mi machines past old owner other image step
  | enginePeerRun i record ingress => exact track_engine_peer_run inv mi machines past old record ingress step
  | engineSchedule picked record => exact track_engine_schedule inv mi machines past old record step
  | engineResume retry answers record => exact track_engine_resume inv mi machines past old record step
  | engineReply call record pending number => exact track_engine_closed_reply inv mi machines past old record pending number step
  | engineExit call other recorded pending nr =>
    exact (record_engine_exit mi other recorded pending nr step).childTrack
      (headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step)
  | reporterExit call other gate pending nr =>
    exact (record_reporter_exit inv mi old other gate pending nr step).childTrack
      (headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step)
  | limitReply call other pending nr zero readable =>
    exact track_limit_reply inv mi machines past old other pending nr zero readable step
  | pauseResume other gate found blocked => exact track_pause_resume inv mi machines past old other gate found blocked step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | reap pid =>
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

end ProvableZdr.Gate.Proof.Extra.ChildTrack
