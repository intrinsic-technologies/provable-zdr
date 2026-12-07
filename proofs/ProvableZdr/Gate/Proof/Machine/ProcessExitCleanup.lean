import ProvableZdr.Gate.Proof.Machine.ProcessExitMemory
import ProvableZdr.Gate.Proof.MachineProcsGroupExit
import ProvableZdr.Gate.Proof.MachineProcsGrowth
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

/-- Stack growth retries keep the selected exiting task. An accepted exit exposes the
process facts of the final execution of the stage. -/
theorem exit_stage_of {s u : KernelState} {tid task work child answers r es}
    {A : KernelData → Prop} (old : A s.external)
    (grow : ∀ k id start count permissions kind, A k → A (StackGrowth.grow k id start count permissions kind))
    (current : s.external.current = some tid)
    (found : s.external.task? tid = some task)
    (body : ∀ {ctx last : Context} {v}, A ctx.kernel → ctx.kernel.current = some tid →
      ctx.kernel.task? tid = some task → (Exit.advance work).run ctx = .ok (v, last) →
      v = .exits ∧ Facts last.kernel child)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  obtain ⟨last, accepted, eq⟩ := runOutcome_ok ran
  have kept : r.outcome = .exits ∧ Facts last.kernel child := by
    refine retry_exit (P := fun k => A k ∧ k.current = some tid ∧ k.task? tid = some task)
      (Q := fun v k => v = .exits ∧ Facts k child) ?_ (fun h => body h.1 h.2.1 h.2.2)
      ⟨old, current, found⟩ accepted
    intro k id start count perm kind h
    refine ⟨grow _ _ _ _ _ _ h.1, ?_⟩
    unfold StackGrowth.grow
    split <;> exact h.2
  rw [(completeSyscall_exits kept.1 done_).1, eq]
  exact kept.2

theorem exit_stage_completed {s u : KernelState} {tid task work child answers r es}
    (old : Facts s.external child) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task)
    (body : ∀ {ctx last : Context} {v}, Facts ctx.kernel child → ctx.kernel.current = some tid →
      ctx.kernel.task? tid = some task → (Exit.advance work).run ctx = .ok (v, last) →
      v = .exits ∧ Facts last.kernel child)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child :=
  exit_stage_of (A := fun k => Facts k child) old (fun _ id start count perm kind h => h.grow id start count perm kind) current found body ran done_

private theorem atTask {k u : KernelData} {tid task} (frame : MemoryFrame k u)
    (found : k.task? tid = some task) : u.task? tid = some task := by
  cases frame; exact found

/-- A cleanup substep may update memory before advancing the caller's exit work. -/
theorem exit_cleanup_stores {ctx last : Context} {tid task work clear v}
    (waits : GateWaits ctx.kernel) (selected : ctx.kernel.current = some tid)
    (owner : ctx.kernel.task? tid = some task) (stage : work.stage = .cleanup)
    (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    v = .exits ∧ ∃ mid next, KernelFrame.StoreEdits ctx.kernel mid ∧
      last.kernel = {mid.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} := by
  unfold Exit.advance at raw
  obtain ⟨caller, _, getId, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, idEq⟩ := run_getCurrent getId
  obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
  obtain ⟨t, _, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, row⟩ := run_getCurrentTask getTask
  obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some, owner,
    Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  cases store : work.childTidStore with
  | some address =>
    rw [store] at raw
    obtain ⟨_, mid, copied, raw⟩ := run_bind_ok raw
    have frame := MemoryFrame.scalar_edits (n := 4) copied
    obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
    cases changeRow; cases finish
    exact ⟨rfl, _, _, frame, rfl⟩
  | none =>
    rw [store] at raw
    dsimp only at raw
    split at raw
    · obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact ⟨rfl, _, _, .refl _, rfl⟩
    · obtain ⟨_, mid, cleanup, raw⟩ := run_bind_ok raw
      have frame := MemoryFrame.exitCleanup_edits waits cleanup
      obtain ⟨_, _, changeRow, finish⟩ := run_bind_ok raw
      cases changeRow; cases finish
      exact ⟨rfl, _, _, frame, rfl⟩


/-- A cleanup substep may update memory before advancing the caller's exit work. -/
theorem exit_cleanup_body {ctx last : Context} {tid task work child clear v}
    (prior : Facts ctx.kernel child) (selected : ctx.kernel.current = some tid)
    (owner : ctx.kernel.task? tid = some task) (stage : work.stage = .cleanup)
    (raw : (Exit.advance work clear).run ctx = .ok (v, last)) :
    v = .exits ∧ ∃ mid next, MemoryFrame ctx.kernel mid ∧
      last.kernel = {mid.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} := by
  obtain ⟨exits, mid, next, stores, shape⟩ := exit_cleanup_stores prior.waits selected owner stage raw
  exact ⟨exits, mid, next, MemoryFrame.of_stores stores, shape⟩

/-- The initial TID store, entry into do_exit, and robust-list cleanup all leave the
exiting task in its process and clear the selection. -/
theorem exit_cleanup_completed {s u : KernelState} {tid task work child answers r es}
    (old : Facts s.external child) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply exit_stage_completed old current found _ ran done_
  intro ctx last v prior selected owner raw
  have held : task.holdsResources = true := by simp [Task.holdsResources, Task.exitWork, phase, stage]
  obtain ⟨exits, mid, next, frame, eq⟩ := exit_cleanup_body prior selected owner stage raw
  rw [eq]
  exact ⟨exits, (frame.holds prior).advanceExitWork (atTask frame owner) phase held next⟩

end ProvableZdr.Gate.Proof.Procs
