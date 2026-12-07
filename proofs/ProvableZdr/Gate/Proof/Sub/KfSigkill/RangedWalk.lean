import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.Transition
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Files.Attempts
import ProvableZdr.Gate.Proof.MachineProcsRun

/-! # `Ranged` along a reached history

Every queued signal number and every recorded exit status stays in range (`Ranged`) at every
reached state. The induction is over `Reached`. At each step the kernel facts `MachineInv` hold at
the source (the caller supplies them through `fields`).

This file proves the decisions whose kernel effect keeps or retains the signal views (network,
timer, external reap), the instruction attempt (`run`, including an accepted trap), and boot. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserProofs VM

/-- Keeping every task's signal view, and each group row's signal view, keeps `Ranged`. -/
theorem Ranged.of_views {k u : KernelData}
    (tasks : ∀ q, (u.task? q).map taskSignalView = (k.task? q).map taskSignalView)
    (procs : ∀ pid p, u.process? pid = some p →
      ∃ old, k.process? pid = some old ∧ processSignalView p = processSignalView old)
    (r : Ranged k) : Ranged u := by
  have back {q t} (found : u.task? q = some t) :
      ∃ old, k.task? q = some old ∧ t.exitWork = old.exitWork ∧ t.pendingSignals = old.pendingSignals := by
    have same := tasks q
    cases prev : k.task? q with
    | none => simp [found, prev] at same
    | some old =>
      have eq : taskSignalView t = taskSignalView old := by simpa [found, prev] using same
      simp only [taskSignalView, Prod.mk.injEq] at eq
      exact ⟨old, rfl, eq.2.1, eq.2.2.1⟩
  have group {pid p} (found : u.process? pid = some p) :
      ∃ old, k.process? pid = some old ∧ p.sharedPending = old.sharedPending ∧
        p.groupExit = old.groupExit ∧ p.leaderExitStatus = old.leaderExitStatus := by
    obtain ⟨old, was, eq⟩ := procs pid p found
    simp only [processSignalView, Prod.mk.injEq] at eq
    exact ⟨old, was, eq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q t found i mem
    obtain ⟨old, was, _, pend⟩ := back found
    exact r.pending q old was i (pend ▸ mem)
  · intro q t w found work
    obtain ⟨old, was, wk, _⟩ := back found
    exact r.work q old w was (wk ▸ work)
  · intro pid p found i mem
    obtain ⟨old, was, sh, _, _⟩ := group found
    exact r.shared pid old was i (sh ▸ mem)
  · intro pid p st found g
    obtain ⟨old, was, _, g', _⟩ := group found
    exact r.group pid old st was (g' ▸ g)
  · intro pid p st found l
    obtain ⟨old, was, _, _, l'⟩ := group found
    exact r.leader pid old st was (l' ▸ l)

theorem Ranged.of_retained {k u : KernelData}
    (tasks : ∀ q, (u.task? q).map taskSignalView = (k.task? q).map taskSignalView)
    (procs : ∀ pid p, u.process? pid = some p → k.process? pid = some p) (r : Ranged k) : Ranged u :=
  Ranged.of_views tasks (fun pid p found => ⟨p, procs pid p found, rfl⟩) r

theorem Ranged.of_setter {k u : KernelData} (fr : SetterFrame k u) (r : Ranged k) : Ranged u :=
  Ranged.of_views fr.tasks (fun pid p found => by
    have same := fr.processes pid
    cases prev : k.process? pid with
    | none => simp [found, prev] at same
    | some old => exact ⟨old, rfl, by simpa [found, prev] using same⟩) r

theorem ranged_boot {b s} (loaded : sBoot installed gateElf b = some s) : Ranged s.external := by
  have quiet := Cleanup.boot_pid1_signals_quiet loaded
  have domain := ProcessDomain.boot loaded
  obtain ⟨facts, _⟩ := boot_pid1_process loaded
  have onlyInit {q t} (found : s.external.task? q = some t) : q = pid1 := by
    have mem : q ∈ s.external.tasks :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
    rcases domain.task q mem with rfl | impossible
    · rfl
    · cases impossible
  have onlyGroup {pid p} (found : s.external.process? pid = some p) : pid = .namespaceInit := by
    have mem : pid ∈ s.external.processes :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
    rcases domain.group pid mem with rfl | impossible
    · rfl
    · cases impossible
  obtain ⟨t1, t1At, _, t1Live, _⟩ := facts.task
  obtain ⟨g, gAt, gLive, gLeader, _⟩ := facts.group
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q t found i mem
    obtain rfl := onlyInit found
    simp [(quiet.task _ found).1] at mem
  · intro q t w found work
    obtain rfl := onlyInit found
    obtain rfl := Option.some.inj (t1At.symm.trans found)
    rw [t1Live] at work; cases work
  · intro pid p found i mem
    obtain rfl := onlyGroup found
    simp [quiet.group _ found] at mem
  · intro pid p st found g'
    obtain rfl := onlyGroup found
    obtain rfl := Option.some.inj (gAt.symm.trans found)
    rw [gLive] at g'; cases g'
  · intro pid p st found l
    obtain rfl := onlyGroup found
    obtain rfl := Option.some.inj (gAt.symm.trans found)
    rw [gLeader] at l; cases l

/-- Network events, timer expiry and external reaping. -/
theorem ranged_environment {s u : KernelState} {d es} (step : Engine.step P s d = .next u es)
    (env : (∃ id ev, d = .network id ev) ∨ (∃ file a, d = .trigger file a) ∨ (∃ pid, d = .reapExternal pid))
    (r : Ranged s.external) : Ranged u.external :=
  Ranged.of_retained (environment_task_signalView step env)
    (fun _ _ found => environment_process_retained step env found) r

/-- `accepted_trap_groupExit` (`Machine/RunTrap.lean`), a copy of its proof, with the range of the
committed status kept. -/
theorem accepted_trap_range {s mid u : KernelState} {i tid trap es}
    (mi : MachineInv s) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .trap trap mid) (ref : KernelData.TaskAt mid.external tid)
    (edge : Engine.trapped P mid ref trap i.failingFrameGrowths = .next u es) :
    ∃ (proc : Process) (signal : Nat),
      mid.external.process? ref.task.process = some proc ∧
      Contracts.Attempt.StatusRange (.killed signal true) ∧
      u = {mid with external := startGroupExitMembers mid.external ref.task.process proc (.killed signal true) (mid.external.threadsInOrder ref.task.process)} := by
  obtain ⟨host, groups, threads⟩ := Files.attempt_processes
    ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i task (.inr (.inr ⟨trap, ran⟩))
  have same := threads tid
  rw [show mid.external.task? tid = some ref.task from Option.get_mem ref.present,
    show s.external.task? tid = some task.task from Option.get_mem task.present] at same
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨proc, was⟩ := Procs.row_process (t := task.task) facts.tasks (Option.get_mem task.present)
  have present : mid.external.process? ref.task.process = some proc := by
    simpa only [KernelData.process?, groups, Option.some.inj same] using was
  have actions : Files.defaultActions mid.external := fun q p hit =>
    mi.defaultActions q p (by simpa only [KernelData.process?, groups] using hit)
  by_cases parent : ref.task.process = .namespaceInit
  · exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.trapped_init)
      ref parent (host.trans mi.pid1.pid1Process.rootNamespace) (actions .namespaceInit) edge).elim
  obtain ⟨init, found, root, _, _⟩ := mi.pid1.pid1Process.task
  have live := threads pid1
  rw [found] at live
  obtain ⟨top, lookup, group⟩ := Option.map_eq_some_iff.mp live
  cases gap : Signal.pastEndGap mid.external ref.task trap with
  | true => simp [Engine.trapped, present, gap] at edge
  | false =>
    cases sig : (if Signal.pastEndFault mid.external ref.task trap then some Signal.SIGBUS
        else Signal.trapSignal trap mid) with
    | none => simp [Engine.trapped, present, gap, sig] at edge
    | some signal =>
      have unhandled := forcedHandler_of_disposition (task := ref.task) (actions _ _ present signal)
      obtain ⟨model, _, range, _⟩ := unhandled_child_trap ref trap _ present parent
        (Procs.fatal_has_peer lookup (group.trans root) parent)
        (by simp [ProcessId.requireNotGlobalInit, parent]) gap sig unhandled
      exact ⟨proc, signal, present, range, (Step.Result.next.inj (edge.symm.trans model)).1⟩

/-- An instruction attempt: a completed instruction or a syscall entry keeps every signal view; an
accepted trap commits its group to an in-range fatal status. -/
theorem ranged_run {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) (r : Ranged s.external) : Ranged u.external := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  have attempted {a b : KernelState} {tid} (i : StepInputs) (t : KernelData.UserExecution a.external tid)
      (ran : Attempt.run P a t i = .completed b ∨ Attempt.run P a t i = .syscall b ∨
        ∃ fault, Attempt.run P a t i = .trap fault b) : SetterFrame a.external b.external := by
    have groups := (Files.attempt_processes platform i t ran).2.1
    exact ⟨fun q => (attempt_signalFrame platform.signalFrame q i t ran).symm,
      fun q => by simp only [KernelData.process?, groups]⟩
  have entered {k v : KernelData} {tid} (caller : KernelData.UserExecution v tid) (entry : SyscallEntry)
      (base : SetterFrame k v) : SetterFrame k (v.setTask tid {caller.task with phase := .syscall entry}) := by
    apply base.trans
    apply (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.set_task_from_source)
      (.refl v) (show v.task? tid = some caller.task from Option.get_mem caller.present)
    have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
    simp [taskSignalView, Task.exitWork, ph]
  rcases Files.run_relation_or_trapped SetterFrame attempted entered step with
    kept | ⟨tid, task, mid, trap, ref, _, _, ran, _, kept, edge⟩
  · exact Ranged.of_setter kept r
  · obtain ⟨proc, signal, present, range, rfl⟩ := accepted_trap_range mi task ran ref edge
    have rMid := Ranged.of_setter kept r
    have statusRange : Contracts.Attempt.StatusRange (proc.groupExit.getD (.killed signal true)) := by
      cases g : proc.groupExit with
      | none => exact range
      | some st => exact rMid.group _ proc st present g
    exact (startGroup_sig (owner := tid) mid.external ref.task.process proc (.killed signal true)
      (mid.external.threadsInOrder ref.task.process) present
      (fun m mem => (InitSame.threadsInOrder_mem mem).2)).2 statusRange rMid

/-! ## Delivery readiness and schedule -/

theorem pid1Quiet_of_setter {k u : KernelData} (fr : SetterFrame k u) (old : Cleanup.Pid1SignalsQuiet k) :
    Cleanup.Pid1SignalsQuiet u := by
  refine ⟨fun t found => ?_, fun p found => ?_⟩
  · obtain ⟨o, was, _, _, pend, wake, mask⟩ := SigStep.view_back fr found
    obtain ⟨p0, w0, m0⟩ := old.task o was
    exact ⟨pend.trans p0, wake.trans w0, mask.trans m0⟩
  · obtain ⟨o, was, sh, _, _⟩ := fr.retained found
    exact sh ▸ old.group o was

/-- Every task of a kernel with PID 1 quiet, default actions and leader tasks is ready for
`deliverSignals_sig`. -/
theorem deliverReady_of {k : KernelData} (quiet : Cleanup.Pid1SignalsQuiet k) (parent : Pid1ProcessFacts k)
    (actions : Files.defaultActions k) (leaders : Procs.TaskLeaders k)
    (rows : ∀ q t, k.task? q = some t → ∃ p, k.process? t.process = some p) (tid : Tid) :
    DeliverReady k tid := by
  intro task found
  by_cases isInit : tid = pid1
  · subst isInit; exact .inl (quiet.not_pending found)
  · refine .inr ⟨?_, isInit, parent, ?_⟩
    · rw [leaders tid task found]
      intro eq
      apply isInit
      have v := congrArg ProcessId.val eq
      change tid.val = 1 at v
      cases tid; cases v; rfl
    · obtain ⟨p, hp⟩ := rows tid task found
      exact ⟨p, hp, fun n off => (actions _ p hp n).resolve_right (fun ign => by
        simp [Signal.Action.ignores, ign] at off)⟩

/-- `deliverReady_of` at a kernel whose signal views and group table are those of a kernel with
the machine facts. -/
theorem deliverReady_of_setter {s : KernelState} {k : KernelData} (mi : MachineInv s)
    (fr : SetterFrame s.external k) (groups : k.processes = s.external.processes)
    (parent : Pid1ProcessFacts k) (tid : Tid) : DeliverReady k tid := by
  obtain ⟨_, facts⟩ := mi.procs
  refine deliverReady_of (pid1Quiet_of_setter fr mi.pid1.pid1Quiet) parent
    (fun pid p hit => mi.defaultActions pid p (by simpa only [KernelData.process?, groups] using hit))
    (fun q t found => ?_) (fun q t found => ?_) tid
  · obtain ⟨o, was, pr, _⟩ := SigStep.view_back fr found
    exact pr.trans (facts.leaders q o was)
  · obtain ⟨o, was, pr, _⟩ := SigStep.view_back fr found
    obtain ⟨p, hp⟩ := Procs.row_process facts.tasks was
    exact ⟨p, by simpa only [KernelData.process?, groups, pr] using hp⟩

/-- A schedule keeps the signal views, stages a committed group exit, or delivers signals. -/
theorem ranged_schedule {s u : KernelState} {t es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule t) = .next u es) (r : Ranged s.external) : Ranged u.external := by
  cases schedule_step_end mi.pid1.pid1Process step with
  | switched frame => exact Ranged.of_setter frame r
  | @killed mid next _ pid proc status _ frame parent found committed run tasks groups =>
    have rMid := Ranged.of_setter frame r
    by_cases init : pid = .namespaceInit
    · subst init
      exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init)
        parent.rootNamespace run).elim
    obtain ⟨staged, _⟩ := child_fatal_step parent init found status [] false run
    have range : Contracts.Attempt.StatusRange (proc.groupExit.getD status) := by
      rw [committed]; exact rMid.group pid proc status found committed
    have rNext := (startGroup_sig (owner := t) mid.external pid proc status
      (mid.external.threadsInOrder pid) found (fun m mem => (InitSame.threadsInOrder_mem mem).2)).2 range rMid
    rw [← staged] at rNext
    exact Ranged.of_retained (fun q => by simp only [KernelData.task?, tasks])
      (fun pid p f => by simpa only [KernelData.process?, groups] using f) rNext
  | delivered frame parent groups found _ _ run =>
    exact (deliverSignals_sig found (deliverReady_of_setter mi frame groups parent _ _ found) run).ranged
      (Ranged.of_setter frame r)

end ProvableZdr.Gate.Proof.KfSigkill
