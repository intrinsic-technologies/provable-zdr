import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReady
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedWalk
import ProvableZdr.Gate.Proof.Machine.ChildReply
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.StartFields

/-! # `Ranged` along a reply decision

The four branches of `reply_cases`:

* the parent notification does not occur (`noNotification`);
* an observed call: the handler's step is a hypothesis, then completion is under
  `ChildCases.handlerKept`'s `DeliveryReady` (`completeSyscall_ready_sig`, or the exec start);
* an exit stage: its step through completion is a hypothesis;
* the exec completion does not occur (`noExecPhase`);
* a child start: the TID store keeps the tables, then `phase := .user`, then delivery. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- A completed `execve` starts the new image and delivers to the current task. -/
theorem completeSyscall_exec_sig {s u : KernelState} {tid : Tid} {r : Result} {es e sp}
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .executes e sp)
    (completed : Engine.completeSyscall P s tid r = .next u es) :
    ∃ owner, SigStep owner r.kernel u.external := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at completed
  repeat' (first | contradiction | split at completed)
  exact ⟨_, deliverSignals_ready_sig ready completed⟩

/-- `DeliveryReady` survives a task update that keeps every task's group. -/
theorem ready_modifyTask {k : KernelData} (ready : Files.DeliveryReady k) (q : Tid) (f : Task → Task)
    (identity : ∀ t, (f t).process = t.process) : Files.DeliveryReady (k.modifyTask q f) := by
  refine ⟨ready.root, ?_, ready.actions⟩
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst eq
    simpa only [Option.map_map, Function.comp_def, identity] using ready.init
  · exact ready.init

/-- A child start: the TID store keeps the task and group tables, the child enters user mode,
then delivery. -/
theorem start_sig {s u : KernelState} {t : Tid} {task : Task} {ctx address answers result es}
    (mi : MachineInv s) (found : s.external.task? t = some task)
    (phase : task.phase = .starting ctx address)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := result.kernel.modifyTask t fun task => {task with phase := .user}} t
      result.events = .next u es) :
    SigStep t s.external u.external := by
  obtain ⟨tasks, groups⟩ := StartFields.tables ran
  have old := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have ready : Files.DeliveryReady result.kernel := (Walk.run_action (Walk.cloneStart address) ran).ready old
  have stored : SigStep t s.external result.kernel := SigStep.of_tables tasks groups
  have entered : SigStep t result.kernel (result.kernel.modifyTask t fun task => {task with phase := .user}) :=
    SigStep.modifyTask_gen _ t _ (fun _ _ => rfl) (fun _ _ i mem => .inl mem)
      (fun _ _ h => .inl h) (fun ne => absurd rfl ne) (fun ne => absurd rfl ne)
      (fun _ _ _ w wk => by simp [Task.exitWork] at wk)
      (fun t' was h => by
        have here : result.kernel.task? t = some task := by
          simpa only [KernelData.task?, tasks] using found
        rw [here] at was
        cases was
        simp [Task.exitWork, phase] at h)
  exact stored.trans (entered.trans
    (deliverSignals_ready_sig (ready_modifyTask ready t (fun task => {task with phase := .user}) (fun _ => rfl)) done_))

/-- `Ranged` along a reply, given that each handler and each exit stage keeps it (a `SigStep` gives
that by `.ranged`; a fork, which adds a task, is shown directly). -/
theorem ranged_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (handler : ∀ t (call : KernelData.PendingSyscall s.external t) r,
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      Ranged s.external → Ranged r.kernel)
    (exiting : ∀ t task work r, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exiting work →
      Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
      Engine.completeSyscall P s t r = .next u es → Ranged s.external → Ranged u.external)
    (step : Engine.step P s (.reply answers) = .next u es) (rs : Ranged s.external) : Ranged u.external := by
  rcases reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨t, current, cases⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  · rcases cases with ⟨call, r, pending, ran, done_⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
      ⟨task, _, found, phase, _, _⟩ | ⟨task, ctx, addr, r, found, phase, ran, done_⟩
    · obtain ⟨⟨_, ready, noRestore⟩, _⟩ := ChildCases.handlerKept inv mi pending ran
      have rr := handler t call r current pending ran rs
      cases out : r.outcome with
      | executes e sp =>
        obtain ⟨_, c⟩ := completeSyscall_exec_sig ready out done_
        exact c.ranged rr
      | restores c f => exact absurd out (noRestore c f)
      | returns v =>
        exact (completeSyscall_ready_sig ready (fun e sp h => by rw [out] at h; cases h) noRestore done_).ranged rr
      | blocked =>
        exact (completeSyscall_ready_sig ready (fun e sp h => by rw [out] at h; cases h) noRestore done_).ranged rr
      | exits =>
        exact (completeSyscall_ready_sig ready (fun e sp h => by rw [out] at h; cases h) noRestore done_).ranged rr
    · exact exiting t task work r current found phase ran done_ rs
    · exact (ChildCases.noExecPhase mi found phase).elim
    · exact (start_sig mi found phase ran done_).ranged rs

end ProvableZdr.Gate.Proof.KfSigkill
