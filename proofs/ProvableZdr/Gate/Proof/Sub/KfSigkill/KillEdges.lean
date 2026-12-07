import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillDeliver
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive

/-! # `KillStep` on run, network, trigger, reapExternal and schedule edges

None of these edges has an observed call, so the kill clause is vacuous (`KillCall … = false` by
`rfl`) and each is a `KillKeep` step:

* `run`: a user instruction keeps every signal view (`SetterFrame`); a trap of the selected task
  stages its group's exit (`accepted_trap_groupExit`), which gives the child exit work when it is
  the child and leaves the child's row alone otherwise.
* `network`: only sockets and open files change.
* `trigger`, `reapExternal`: no accepted step.
* `schedule`: `Transition.schedule_step_end` — after a `SetterFrame`, the selection keeps every view,
  stages the target's committed group exit, or delivers the target's signals (`deliver_killKeep`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Walk

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall

/-! ## Frames -/

theorem leaders_of_setter {k u : KernelData} (frame : SetterFrame k u) (old : Procs.TaskLeaders k) :
    Procs.TaskLeaders u := by
  intro id t found
  have v := frame.tasks id
  rw [found] at v
  cases hk : k.task? id with
  | none => rw [hk] at v; cases v
  | some t0 =>
    rw [hk] at v
    have same : t.process = t0.process := congrArg (fun x => x.1) (Option.some.inj v)
    rw [same]
    exact old id t0 hk

theorem unblocked_of_setter {k u : KernelData} {t : Tid} (frame : SetterFrame k u)
    (old : KillUnblocked k t) : KillUnblocked u t := by
  intro x found
  have v := frame.tasks t
  rw [found] at v
  cases hk : k.task? t with
  | none => rw [hk] at v; cases v
  | some t0 =>
    rw [hk] at v
    have same : x.blockedSignals = t0.blockedSignals :=
      congrArg (fun x => x.2.2.2.2) (Option.some.inj v)
    rw [same]
    exact old t0 hk

theorem default_of_groups {k u : KernelData} {t : Tid} (groups : u.processes = k.processes)
    (old : KillDefault k t) : KillDefault u t :=
  fun p hit => old p (by simpa only [KernelData.process?, groups] using hit)

/-- A staged exit of a group other than `t`'s keeps `t`'s row. -/
theorem staged_row_any {k : KernelData} {pid : ProcessId} {t : Tid} (leaders : Procs.TaskLeaders k)
    (apart : pid ≠ t.toProcessId) (proc : Process) (status : ExitStatus) :
    RowKept k (startGroupExitMembers k pid proc status (k.threadsInOrder pid)) t := by
  cases h : k.threadsInOrder pid with
  | nil =>
    unfold startGroupExitMembers
    simp only [List.foldl_nil]
    apply RowKept.current
    exact ⟨rfl, by rw [SigStep.process?_modifyProcess', if_neg apart]; rfl⟩
  | cons m rest =>
    obtain ⟨c, x⟩ := m
    obtain ⟨found, proc'⟩ := InitSame.threadsInOrder_mem (k := k) (pid := pid) (x := (c, x))
      (by rw [h]; exact List.mem_cons_self ..)
    dsimp only at found proc'
    subst proc'
    have ne : c ≠ t := by
      rintro rfl
      exact apart (leaders c x found)
    rw [← h]
    exact staged_row leaders found ne apart proc status

/-! ## Run -/

theorem run_killStep {h s i u es tid} (held : Held h s)
    (step : Engine.step P s (.run i) = .next u es) : KillStep ⟨s, .run i, u, es⟩ tid := by
  have mi := held.1
  obtain ⟨_, facts⟩ := mi.procs
  refine KillStep.of_keep ?_ rfl
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  obtain normal | ⟨owner, task, mid, trap, ref, _, _, ran, _, frame, edge⟩ :=
    Files.run_relation_or_trapped (fun k v => SetterFrame k v)
      (fun i owner ran =>
        ⟨fun q => (attempt_signalFrame platform.signalFrame q i owner ran).symm,
         fun q => by simp only [KernelData.process?, (Files.attempt_processes platform i owner ran).2.1]⟩)
      (fun {k v tid} caller e prior => by
        have found : v.task? tid = some caller.task := Option.get_mem caller.present
        have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
        refine prior.trans (setter_setTask (.refl v) found ?_)
        simp [taskSignalView, Task.exitWork, ph]) step
  · exact KillKeep.of_setter normal
  · obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    refine (KillKeep.of_setter frame).trans ?_
    have leadersMid := leaders_of_setter frame facts.leaders
    have found : mid.external.task? owner = some ref.task := Option.get_mem ref.present
    by_cases same : owner = tid
    · subst same
      exact KillKeep.of_exiting (staged_exiting leadersMid found proc _)
    · refine KillKeep.of_row leadersMid (staged_row leadersMid found same ?_ proc _)
      rw [leadersMid owner ref.task found]
      exact toProcessId_ne same

/-! ## Network, trigger, reapExternal -/

theorem network_killStep {s id ev u es tid}
    (step : Engine.step P s (.network id ev) = .next u es) : KillStep ⟨s, .network id ev, u, es⟩ tid := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  have tasks : u.external.tasks = s.external.tasks := by
    have h := congrArg (fun z : KernelState => z.external.tasks) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have groups : u.external.processes = s.external.processes := by
    have h := congrArg (fun z : KernelState => z.external.processes) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  exact KillStep.of_setter (.of_tables tasks groups) rfl

theorem trigger_killStep {h s id answers u es tid} (held : Held h s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    KillStep ⟨s, .trigger id answers, u, es⟩ tid := by
  rw [VM.engine_trigger_unarmed id answers held.1.timers.unarmed] at step
  contradiction

theorem reapExternal_killStep {h s pid u es tid} (held : Held h s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    KillStep ⟨s, .reapExternal pid, u, es⟩ tid := by
  obtain ⟨_, facts⟩ := held.1.procs
  rw [reapExternal_rejected facts.parents held.1.pid1.pid1Process] at step
  contradiction

/-! ## Schedule -/

/-- `KillDefault` is the one site fact: SIGKILL keeps its default disposition in the child's group. -/
theorem schedule_killStep {h s t u es tid} (held : Held h s)
    (present : (s.external.task? tid).isSome = true) (dfl : KillDefault s.external tid)
    (step : Engine.step P s (.schedule t) = .next u es) : KillStep ⟨s, .schedule t, u, es⟩ tid := by
  have mi := held.1
  obtain ⟨_, facts⟩ := mi.procs
  refine KillStep.of_keep ?_ rfl
  cases schedule_step_end mi.pid1.pid1Process step with
  | switched frame => exact KillKeep.of_setter frame
  | killed frame parent found committed run tasks groups =>
    rename_i mid next pid proc status
    refine (KillKeep.of_setter frame).trans ?_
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
    have back : KillKeep next.external u.external tid :=
      KillKeep.of_setter (.of_tables tasks groups)
    refine KillKeep.trans ?_ back
    rw [staged]
    by_cases own : pid = tid.toProcessId
    · subst own
      have presentMid : (mid.external.task? tid).isSome = true := by
        have v := congrArg Option.isSome (frame.tasks tid)
        simp only [Option.isSome_map] at v
        rw [v]
        exact present
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp presentMid
      have lead : x.process = tid.toProcessId := leadersMid tid x hx
      have ex := staged_exiting leadersMid hx proc status
      rw [lead] at ex
      exact KillKeep.of_exiting ex
    · exact KillKeep.of_row leadersMid (staged_row_any leadersMid own proc status)
  | delivered frame parent groups found _ _ run =>
    refine (KillKeep.of_setter frame).trans ?_
    exact deliver_killKeep (Files.DeliveryReady.of_process parent fun q p hit =>
        mi.defaultActions q p (by simpa only [KernelData.process?, groups] using hit))
      (leaders_of_setter frame facts.leaders)
      (unblocked_of_setter frame (fun x hit => mi.masks.1 tid x hit))
      (default_of_groups groups dfl) run

end ProvableZdr.Gate.Proof.KfSigkill
