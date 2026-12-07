import ProvableZdr.Gate.Proof.Machine.KernelFrame.Devices

/-! # Coverage's `Kept` across the field-level leaves

`Handled.kept` gives `Coverage.Kept` for the leaves of `closedReplyNumbers`. The four leaves proved
on the fields (`dup2`, `pipe2`, `socket`, `arch_prctl`) change no task of PID 1 either: a table
gains a descriptor, a description is installed, or the engine's saved entry is rewritten. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem Quiet.covered {k u : KernelData} (quiet : Quiet k u) : Coverage.Kept k u :=
  Coverage.Kept.same quiet.tasks quiet.current

namespace Handlers
open Walk Installs Transfers

private theorem kept_quiet {k mid u : KernelData}
    (kept : Coverage.Kept k mid ∧ ReadyKept k mid) (quiet : Quiet mid u) :
    Coverage.Kept k u ∧ ReadyKept k u :=
  ⟨kept.1.trans quiet.covered, kept.2.trans (Handled.of_quiet quiet).ready⟩

private theorem device_coverage {k u nr raw} (frame : KernelFrame.Device nr raw k u)
    (sockets : nr = 33 → OnlyVsockSockets k) (plain : nr = 41 → NotFork k)
    (arch : nr = 158 → ∃ id, k.current = some id ∧ id ≠ pid1) : Coverage.Kept k u ∧ ReadyKept k u := by
  obtain ⟨v, w, growth, body, tail⟩ := frame
  have before := growth.quiet
  have compose (kept : Coverage.Kept v w ∧ ReadyKept v w) : Coverage.Kept k u ∧ ReadyKept k u :=
    kept_quiet ⟨before.covered.trans kept.1, ReadyKept.trans (Handled.of_quiet before).ready kept.2⟩ tail
  cases body with
  | dup edits =>
    have net : OnlyVsockSockets v := growth.induct_state (sockets rfl) (by
      intro g id st n region hit h; unfold StackGrowth.grow; split <;> exact h)
    rcases edits with rfl | ⟨_, caller, d, _, _, _, placed | ⟨fd, es, released⟩⟩
    · exact compose ⟨.refl _, .refl _⟩
    · rw [placed] at compose; exact compose ⟨.same rfl rfl, .same⟩
    · have quiet := Quiet.releaseChecked (by exact fun id sock h => net id sock h) released
      apply compose
      refine kept_quiet ?_ quiet
      exact ⟨.same rfl rfl, .same⟩
  | pipe edits =>
    rcases edits with quiet | ⟨mid, caller, fd1, fd2, f1, f2, pipes, quiet, _, placed⟩
    · exact compose ⟨quiet.covered, (Handled.of_quiet quiet).ready⟩
    · rw [placed] at compose
      exact compose ⟨quiet.covered.trans (.same rfl rfl), ReadyKept.trans (Handled.of_quiet quiet).ready ReadyKept.same⟩
  | socket edits =>
    have prior := (plain rfl).of_replied (Handled.of_quiet before).replied
    rcases edits with steady | ⟨_, _, _, _, _, steady, _, placed⟩
    · exact compose ⟨steady.handled.kept prior, steady.handled.ready⟩
    · rw [placed] at compose
      exact compose ⟨(steady.handled.kept prior).trans (.same rfl rfl), ReadyKept.trans steady.handled.ready ReadyKept.same⟩
  | arch edits =>
    obtain ⟨id, current, child⟩ := arch rfl
    have selected := before.current.trans current
    rcases edits with handled | ⟨tid, task, entry, sel, found, placed⟩
    · exact compose ⟨handled.kept (fun _ _ parent => (child (Option.some.inj (selected.symm.trans parent))).elim), handled.ready⟩
    · obtain rfl : tid = id := Option.some.inj (sel.symm.trans selected)
      rw [placed] at compose
      apply compose
      refine ⟨⟨Coverage.Pid1Kept.setTask _ tid _ (fun same => (child same).elim), id⟩, fun ready => ⟨ready.root, ?_, ready.actions⟩⟩
      rw [task?_setTask, ite_eq_right child]
      exact ready.init

/-- `dup2` (33) keeps PID 1's saved context and the default-delivery facts. -/
theorem dup2_kept {k raw answers cpu r} (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) :
    (Coverage.Kept k r.kernel ∧ ReadyKept k r.kernel) ∧ NoRestore r.outcome := by
  obtain ⟨frame, out⟩ := KernelFrame.devices (nr := 33) (by decide) ran
  exact ⟨device_coverage frame (fun _ => sockets) (fun h => (by contradiction)) (fun h => (by contradiction)), out⟩

/-- `pipe2` (293) keeps PID 1's saved context and the default-delivery facts. -/
theorem pipe2_kept {k raw answers cpu r}
    (ran : Syscalls.execute k 293 raw answers cpu = .ok r) :
    (Coverage.Kept k r.kernel ∧ ReadyKept k r.kernel) ∧ NoRestore r.outcome := by
  obtain ⟨frame, out⟩ := KernelFrame.devices (nr := 293) (by decide) ran
  exact ⟨device_coverage frame (fun h => (by contradiction)) (fun h => (by contradiction)) (fun h => (by contradiction)), out⟩

/-- `socket` (41) keeps PID 1's saved context and the default-delivery facts: the pending call is
not `fork`. -/
theorem socket_kept {k raw answers cpu r} (plain : NotFork k)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) :
    (Coverage.Kept k r.kernel ∧ ReadyKept k r.kernel) ∧ NoRestore r.outcome := by
  obtain ⟨frame, out⟩ := KernelFrame.devices (nr := 41) (by decide) ran
  exact ⟨device_coverage frame (fun h => (by contradiction)) (fun _ => plain) (fun h => (by contradiction)), out⟩

/-- `arch_prctl` (158), issued by a task other than PID 1, keeps PID 1's saved context. -/
theorem arch_prctl_kept {k raw answers cpu r} {t : Tid} (current : k.current = some t)
    (child : t ≠ pid1) (ran : Syscalls.execute k 158 raw answers cpu = .ok r) :
    (Coverage.Kept k r.kernel ∧ ReadyKept k r.kernel) ∧ NoRestore r.outcome := by
  obtain ⟨frame, out⟩ := KernelFrame.devices (nr := 158) (by decide) ran
  exact ⟨device_coverage frame (fun h => (by contradiction)) (fun h => (by contradiction)) (fun _ => ⟨t, current, child⟩), out⟩

end Handlers

end ProvableZdr.Gate.Proof
