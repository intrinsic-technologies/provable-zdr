import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRawExit
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveExit
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Contracts.Receive.Pid1KeepCore

/-!
# PID 1's exact phase across a child's exit stage

`ParentRaw.stage` (`Sub/KfFields/ParentRawExit.lean`) keeps PID 1's waits (`WaitBack`) across one
exit stage of a child: the notify stage may auto-reap the child, and `reapProcess` turns an
exact-PID wait for it into `.stalePid`. With namespace init's empty signal table
(`Survive.InitActionsEmpty`), the child's group survives the notification (
`Survive.finish`), so the reaping successor of `Retirement.finish_choices` cannot occur and PID
1's phase is kept exactly (`stage_exact`). `exit_row` is the exit-stage reply: the exact phase, and
the child context of `Receive.ChildCtx` through the `Departs` frame.
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk KernelFrame Procs Procs.ExitGroupCall
open Sub.KfFields.ParentRaw (PhaseEq)

/-- Namespace init's task facts that `Survive.ExitFacts` asks for. -/
theorem init_process {k : KernelData} (ready : Files.DeliveryReady k) :
    ∀ t, k.task? pid1 = some t → t.process = .namespaceInit := by
  intro t found
  have row := ready.init
  rw [found, Option.map_some, Option.some.injEq] at row
  exact row

/-- One exit stage of a child keeps PID 1's phase exactly. -/
theorem stage_exact {ctx last : Context} {tid task work clear out child}
    (s : Active child ctx.kernel) (selected : ctx.kernel.current = some tid)
    (owner : ctx.kernel.task? tid = some task) (ph : task.phase = .exiting work) (off : tid ≠ pid1)
    (empty : Sub.MTruncate.Survive.InitActionsEmpty ctx.kernel)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : PhaseEq ctx.kernel last.kernel := by
  have same {k : KernelData} (eq : k.task? pid1 = ctx.kernel.task? pid1) : PhaseEq ctx.kernel k :=
    congrArg (Option.map Task.phase) eq
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_, mid, next, mem, eq⟩ := exit_cleanup_body s.handler.facts selected owner st ran
    apply same
    rw [eq]
    change (mid.modifyTask tid _).task? pid1 = _
    rw [Procs.task?_modifyTask, ite_eq_right off]
    cases mem
    rfl
  | release =>
    obtain ⟨_, _, _, tasks, _⟩ := exit_release_body s.handler s.sockets selected owner ph st ran
    apply same
    have lookup := VM.finishExitStage_task ctx.kernel tid work .notify pid1
    rw [ite_eq_right off] at lookup
    simpa only [KernelData.task?, tasks] using lookup
  | notify =>
    obtain ⟨_, status, reported, events, frame, finished⟩ :=
      exit_notify_exact s.handler.facts off selected owner st ran
    have before : PhaseEq ctx.kernel ((VM.retireExitTask ctx.kernel tid task.process).modifyProcess
        tid.toProcessId fun p => {p with groupExit := some status, leaderExitStatus := some reported}) :=
      same ((frame.task pid1).trans (ite_eq_right off))
    rcases frame.finish_choices s.handler.facts s.init s.quiet s.handler.ready.actions off finished
      with eq | eq
    · rw [eq]; exact before
    · exfalso
      have leader := s.handler.facts.leaders tid task owner
      have other : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
      have facts : Sub.MTruncate.Survive.ExitFacts ctx.kernel :=
        ⟨s.handler.facts.parents, s.handler.facts.initParent, init_process s.handler.ready, empty⟩
      have facts' := facts.departs (Departs.retired ctx.kernel tid task.process off).1
      obtain ⟨g, group⟩ := row_process s.handler.facts.tasks owner
      have m : Sub.MTruncate.Survive.Present tid.toProcessId ctx.kernel := by
        rw [← leader]
        exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some group)
      have m' := Sub.MTruncate.Survive.Keeps.retired tid.toProcessId ctx.kernel tid task.process m
      have pres := Sub.MTruncate.Survive.finish m' facts' other finished
      rw [eq] at pres
      simp [Sub.MTruncate.Survive.Present, KernelData.reapProcess, KernelData.modifyProcess] at pres

/-- The child context of `Receive.ChildCtx` follows the `Departs` frame. -/
theorem ChildCtx.of_departs {k u : KernelData} (hc : Receive.ChildCtx k) (d : Departs k u) :
    Receive.ChildCtx u := by
  obtain ⟨t, found, proc⟩ := hc.init
  obtain ⟨t', hit, same, _⟩ := d.init t found
  refine ⟨d.host ▸ hc.root, ⟨t', hit, same.trans proc⟩, ?_, ?_, ?_⟩
  · intro pid p got sig
    obtain ⟨p0, was, acts, _⟩ := d.groups pid p got
    have := hc.actions pid p0 was sig
    simpa only [Process.action, acts] using this
  · exact fun now => hc.notCur (d.kept.selected now)
  · intro tid task got off
    obtain ⟨old, was, _, _, proc', _⟩ := d.tasks tid task got
    rw [proc']
    exact hc.nonInit tid old was off

/-- The child context at a machine-invariant state when a task other than PID 1 is current. -/
theorem childCtx_of_mi {s : KernelState} (mi : MachineInv s) (off : s.external.current ≠ some pid1) :
    Receive.ChildCtx s.external := by
  obtain ⟨init, found, group, _, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨_, facts⟩ := mi.procs
  refine ⟨mi.pid1.pid1Process.rootNamespace, ⟨init, found, group⟩, mi.defaultActions, off, ?_⟩
  intro tid task hit ne
  rw [facts.leaders tid task hit]
  intro eq
  exact ne (congrArg ProcessId.leaderTid eq)

/-- A child's exit-stage reply keeps PID 1's phase exactly and the child context. -/
theorem exit_row {s : KernelState} {answers t task work r} (mi : MachineInv s)
    (empty : Sub.MTruncate.Survive.InitActionsEmpty s.external) (off : t ≠ pid1)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    PhaseEq s.external r.kernel ∧ Receive.ChildCtx r.kernel := by
  refine ⟨?_, ChildCtx.of_departs (childCtx_of_mi mi (fun now => off (Option.some.inj
    (current.symm.trans now)))) (childExitDeparts mi current found phase ran).1⟩
  obtain ⟨child, old⟩ := mi.procs
  obtain ⟨last, accepted, kernel⟩ := runOutcome_ok ran
  rw [kernel]
  unfold Syscalls.advanceExit at accepted
  exact retry_exit (body := Exit.advance work) (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩)
    (P := fun k => Active child k ∧ (k.current = some t ∧ k.task? t = some task) ∧ PhaseEq s.external k ∧
      Sub.MTruncate.Survive.InitActionsEmpty k)
    (Q := fun _ k => PhaseEq s.external k)
    (fun k id addr n perm kind h => ⟨h.1.grow id addr n perm kind, (by
      unfold StackGrowth.grow; split <;> exact h.2.1), h.2.2.1.trans (PhaseEq.grow (show PhaseEq k k from rfl) ..),
      by unfold StackGrowth.grow; split <;> exact h.2.2.2⟩)
    (fun h one => h.2.2.1.trans (stage_exact h.1 h.2.1.1 h.2.1.2 phase off h.2.2.2 one))
    ⟨.of_machine mi old, ⟨current, found⟩, (show PhaseEq s.external s.external from rfl), empty⟩ accepted

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
