import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalStatus
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalGoodDeliver
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvConnect
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.KernelEffects

/-! # `StatusStep` on run, schedule and network edges

None of these edges has an observed call (no reap) or a reply (no loader death), and none emits an
exit event (`run_noExits`, `Extra.EngineReplay.scheduleEvents`, `network_noExits`). The child's
status fields (the producers of the parent's `KillEdges.lean`, with `ConditionalStep`):

* `run`: a user instruction keeps every signal view (`SetterFrame`); a trap of the selected task
  stages its group's exit (`accepted_trap_groupExit`). PID 1 never traps there; the child does not
  trap before its exec (`PreExecNoTrap`), and another task's group is not the child's.
* `schedule`: `schedule_step_end` — after a `SetterFrame`, the selection keeps every view, stages
  the target's committed group exit, or delivers the target's signals (`deliverSignals_good`).
* `network`: only sockets and open files change. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Walk
open Contracts.Attempt

/-! ## Events -/

/-- A run edge emits nothing or the local trap event. -/
theorem run_noExits {s u : KernelState} {i es} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : NoExits es := by
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => simp [user] at step
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task i <;> simp only [ran] at step
      case reject => contradiction
      case gap => contradiction
      case completed => cases step; exact NoExits.nil
      case syscall next =>
        cases caller : next.external.userExecution? tid with
        | none => rw [caller] at step; contradiction
        | some nextTask => rw [caller] at step; cases step; exact NoExits.nil
      case trap trap mid =>
        cases reached : mid.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          rw [(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.KernelEffects
            ProvableZdr.Gate.Proof.Extra.EngineReplay.trapEvents) mi task ran ref step]
          intro pid st mem
          simp at mem

theorem deliver_ev (id : SocketId) (ev : Socket.NetworkEvent) :
    EvSafe (LinuxUser.Syscalls.Socket.Network.deliver id ev) := by
  unfold LinuxUser.Syscalls.Socket.Network.deliver
  repeat' first
    | with_reducible exact EvSafe.inetEmit _ _
    | ev_walk
    | ev_step

theorem network_run {s u : KernelState} {id ev es}
    (step : Engine.step P s (.network id ev) = .next u es) :
    ∃ r, Syscalls.run s.external [] (LinuxUser.Syscalls.network id ev) (Engine.cpuInfo P) = .ok r ∧
      u.external = r.kernel ∧ es = r.events := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  cases ran : Syscalls.run s.external [] (LinuxUser.Syscalls.network id ev) (Engine.cpuInfo P) with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok result =>
    rw [ran] at step
    dsimp only [Rseq.guardTransition] at step
    split at step <;> try contradiction
    cases step
    exact ⟨result, rfl, rfl, rfl⟩

/-- A network edge emits socket outputs only. -/
theorem network_noExits {s u : KernelState} {id ev es}
    (step : Engine.step P s (.network id ev) = .next u es) : NoExits es := by
  obtain ⟨r, ran, _, evs⟩ := network_run step
  obtain ⟨v, last, body, _, events⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOuter ProvableZdr.Gate.Proof.KfSigkill.run_value_events) ran
  rw [evs, events]
  have safe : EvSafe (LinuxUser.Syscalls.network id ev) := by
    unfold LinuxUser.Syscalls.network
    exact deliver_ev id ev
  exact safe body NoExits.nil

/-! ## The producers -/

/-- A run edge. The child does not trap before its exec. -/
theorem run_status_when {voluntary} (noTrap : PreExecNoTrap) : StatusForWhen voluntary fun d => ∃ i, d = .run i := by
  intro h s w d u es tid L which inv src other gate _ step _ _ good
  obtain ⟨i, rfl⟩ := which
  have mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  have quiet := run_noExits mi step
  refine StatusEdge.of_step ?_ good (fun st mem => absurd mem (quiet _ st))
    (fun l => (not_loader_of (fun a d => by cases d) l).elim)
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  obtain normal | ⟨owner, task, mid, trap, ref, cur, _, ran, _, frame, edge⟩ :=
    Files.run_relation_or_trapped (fun k v => SetterFrame k v)
      (fun i owner ran =>
        ⟨fun q => (attempt_signalFrame platform.signalFrame q i owner ran).symm,
         fun q => by simp only [KernelData.process?, (Files.attempt_processes platform i owner ran).2.1]⟩)
      (fun {k v tid} caller e prior => by
        have found : v.task? tid = some caller.task := Option.get_mem caller.present
        have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
        refine prior.trans (setter_setTask (.refl v) found ?_)
        simp [taskSignalView, Task.exitWork, ph]) step
  · exact ConditionalStep.setter normal
  · obtain ⟨proc, sig, found, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    refine (ConditionalStep.setter frame).trans ?_
    have leadersMid := leaders_of_setter frame facts.leaders
    have hit : mid.external.task? owner = some ref.task := Option.get_mem ref.present
    by_cases same : owner = tid
    · subst same
      have resumable : (Extra.taskResume? s owner).isSome = true := by
        have at0 : s.external.task? owner = some task.task := Option.get_mem task.present
        have ph : task.task.phase = .user := Procs.user_of_isUser task.user
        simp [Extra.taskResume?, at0, ph, cur]
      exact absurd ran (noTrap task inv other (gate resumable))
    · have apart : ref.task.process ≠ tid.toProcessId := by
        rw [leadersMid owner ref.task hit]
        exact toProcessId_ne same
      exact staged_good_when other found (fun x hx => leadersMid tid x hx)
        (fun eq _ => absurd eq apart) (fun eq _ => absurd eq apart)

/-- A schedule edge. -/
theorem schedule_status_when {voluntary} : StatusForWhen voluntary fun d => ∃ t, d = .schedule t := by
  intro h s w d u es tid L which inv src other gate _ step _ _ good
  obtain ⟨t, rfl⟩ := which
  have mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  have silent := Extra.EngineReplay.scheduleEvents mi step
  refine StatusEdge.of_step ?_ good (fun st mem => by rw [silent] at mem; cases mem)
    (fun l => (not_loader_of (fun a d => by cases d) l).elim)
  cases schedule_step_end mi.pid1.pid1Process step with
  | switched frame => exact ConditionalStep.setter frame
  | killed frame parent found committed run tasks groups =>
    rename_i mid next pid proc status
    refine (ConditionalStep.setter frame).trans ?_
    have leadersMid := leaders_of_setter frame facts.leaders
    have notInit : pid ≠ .namespaceInit := by
      intro eq
      subst eq
      obtain ⟨g, hg, ge, _, _⟩ := parent.group
      rw [hg] at found
      cases found
      rw [ge] at committed
      cases committed
    obtain ⟨staged, _⟩ := child_fatal_step parent notInit found status [] false run
    refine ConditionalStep.trans ?_ (ConditionalStep.setter (.of_tables tasks groups))
    rw [staged]
    exact staged_good_when other found (fun x hx => leadersMid tid x hx)
      (fun _ fresh => by rw [fresh] at committed; cases committed)
      (fun _ fresh => by rw [fresh] at committed; cases committed)
  | delivered frame parent groups found _ _ run =>
    refine (ConditionalStep.setter frame).trans ?_
    have leadersMid := leaders_of_setter frame facts.leaders
    exact deliverSignals_good other (Files.DeliveryReady.of_process parent fun q p hit =>
        mi.defaultActions q p (by simpa only [KernelData.process?, groups] using hit))
      (fun x hx => leadersMid t x hx) (fun x hx => leadersMid tid x hx) run

/-- A network edge. -/
theorem network_status_when {voluntary} : StatusForWhen voluntary fun d => ∃ id ev, d = .network id ev := by
  intro h s w d u es tid L which inv src other gate _ step _ _ good
  obtain ⟨id, ev, rfl⟩ := which
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  have tasks : u.external.tasks = s.external.tasks := by
    have h := congrArg (fun z : KernelState => z.external.tasks) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have groups : u.external.processes = s.external.processes := by
    have h := congrArg (fun z : KernelState => z.external.processes) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have quiet := network_noExits step
  exact StatusEdge.of_step (ConditionalStep.tables tasks groups) good (fun st mem => absurd mem (quiet _ st))
    (fun l => (not_loader_of (fun a d => by cases d) l).elim)

theorem run_status (noTrap : PreExecNoTrap) : StatusFor fun d => ∃ i, d = .run i :=
  StatusForWhen.unrestricted (run_status_when noTrap)

theorem schedule_status : StatusFor fun d => ∃ t, d = .schedule t :=
  StatusForWhen.unrestricted schedule_status_when

theorem network_status : StatusFor fun d => ∃ id ev, d = .network id ev :=
  StatusForWhen.unrestricted network_status_when

end ProvableZdr.Gate.Proof.KfSigkill
