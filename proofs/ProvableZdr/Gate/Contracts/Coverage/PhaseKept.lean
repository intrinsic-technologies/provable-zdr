import ProvableZdr.Gate.Contracts.Coverage.MachineFields

/-! # Kernel steps that keep PID 1's saved context

`Pid1Kept k u` is the kernel-side frame of the `pid1Ctx` field: PID 1's task in `u` has a phase
that saves no user context, or the context it saves is the one `k` saved, possibly moved between
the pending and blocked phases of one call, or completed with a return value and
parked. Two transitions are outside it and are handled where they happen: a switch away from
running PID 1, which parks the live registers, and PID 1's arrival at `SYSCALL`, which saves a
new entry. -/

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup

/-- The phase holds the saved syscall entry `entry`. -/
def Carries (phase : Task.Phase) (entry : SyscallEntry) : Prop :=
  phase = .syscall entry ∨ (∃ wait, phase = .blocked entry wait) ∨
    ∃ code, phase = .interrupted entry code

/-- `new` saves nothing `old` did not: the same parked context, the same call's entry, or that
entry completed with a return value. No call becomes interrupted: PID 1 has no pending signal
(`Cleanup.Pid1SignalsQuiet`), and only a pending signal interrupts a blocked call. -/
def PhaseKept (old new : Task.Phase) : Prop :=
  match new with
  | .parked ctx => old = .parked ctx ∨ ∃ entry v, Carries old entry ∧ ctx = entry.complete v
  | .syscall entry => old = .syscall entry ∨ ∃ wait, old = .blocked entry wait
  | .blocked entry _ =>
      (∃ wait, old = .blocked entry wait) ∨
        (old = .syscall entry ∧ (Engine.syscallNumber entry.context).toNat ≠ 57)
  | .interrupted entry code => old = .interrupted entry code
  | .starting context address => old = .starting context address
  | .exec => old = .exec
  | _ => True

theorem PhaseKept.refl (phase : Task.Phase) : PhaseKept phase phase := by
  cases phase <;> simp [PhaseKept, Carries]

theorem Carries.of_kept {old new : Task.Phase} {entry : SyscallEntry} (kept : PhaseKept old new)
    (carries : Carries new entry) : Carries old entry := by
  rcases carries with rfl | ⟨wait, rfl⟩ | ⟨code, rfl⟩
  · rcases kept with same | ⟨wait, waits⟩
    · exact .inl same
    · exact .inr (.inl ⟨wait, waits⟩)
  · rcases kept with ⟨prior, waits⟩ | ⟨pending, _⟩
    · exact .inr (.inl ⟨prior, waits⟩)
    · exact .inl pending
  · exact .inr (.inr ⟨code, kept⟩)

theorem PhaseKept.trans {a b c : Task.Phase} (ab : PhaseKept a b) (bc : PhaseKept b c) :
    PhaseKept a c := by
  cases c with
  | parked ctx =>
    rcases bc with rfl | ⟨entry, v, carries, rfl⟩
    · exact ab
    · exact .inr ⟨entry, v, carries.of_kept ab, rfl⟩
  | syscall entry =>
    rcases bc with rfl | ⟨wait, rfl⟩
    · exact ab
    · rcases ab with ⟨prior, waits⟩ | ⟨pending, _⟩
      · exact .inr ⟨prior, waits⟩
      · exact .inl pending
  | blocked entry wait =>
    rcases bc with ⟨mid, rfl⟩ | ⟨rfl, number⟩
    · exact ab
    · rcases ab with pending | ⟨prior, waits⟩
      · exact .inr ⟨pending, number⟩
      · exact .inl ⟨prior, waits⟩
  | interrupted entry code => cases bc; exact ab
  | starting context address => cases bc; exact ab
  | exec => cases bc; exact ab
  | user | trapped _ | exiting _ => trivial

/-- A phase that saves no user context is kept from every phase. -/
theorem PhaseKept.user (old : Task.Phase) : PhaseKept old .user := trivial

theorem MeasuredEntry.of_carries {phase : Task.Phase} {entry : SyscallEntry}
    (saved : SavedCtx phase) (carries : Carries phase entry) : MeasuredEntry entry := by
  rcases carries with rfl | ⟨wait, rfl⟩ | ⟨code, rfl⟩
  · exact saved
  · exact saved.1
  · exact saved.elim

/-- The field's phase clause follows a kept phase. -/
theorem SavedCtx.of_kept {old new : Task.Phase} (saved : SavedCtx old) (kept : PhaseKept old new)
    (send : ∀ e it, new = .blocked e (.socket (.vsock (.send it))) →
      (Engine.syscallNumber e.context).toNat = 1) : SavedCtx new := by
  cases new with
  | parked ctx =>
    rcases kept with rfl | ⟨entry, v, carries, rfl⟩
    · exact saved
    · have measured := MeasuredEntry.of_carries saved carries
      obtain ⟨_, _, _, _, df⟩ := measured
      exact ⟨.inr ⟨entry, v, MeasuredEntry.of_carries saved carries, rfl⟩, df v⟩
  | syscall entry =>
    rcases kept with rfl | ⟨wait, rfl⟩
    · exact saved
    · exact saved.1
  | blocked entry wait =>
    rcases kept with ⟨prior, rfl⟩ | ⟨rfl, number⟩
    · exact ⟨saved.1, saved.2.1, fun it eq => send entry it (eq ▸ rfl)⟩
    · exact ⟨saved, number, fun it eq => send entry it (eq ▸ rfl)⟩
  | interrupted entry code => cases kept; exact saved
  | starting context address => cases kept; exact saved
  | exec => cases kept; exact saved
  | user | trapped _ | exiting _ => trivial

/-- PID 1's task in `u`, if any, was there in `k` and keeps its saved context. -/
def Pid1Kept (k u : KernelData) : Prop :=
  ∀ new, u.task? pid1 = some new → ∃ old, k.task? pid1 = some old ∧ PhaseKept old.phase new.phase

namespace Pid1Kept

theorem refl (k : KernelData) : Pid1Kept k k :=
  fun task found => ⟨task, found, .refl _⟩

theorem trans {a b c : KernelData} (ab : Pid1Kept a b) (bc : Pid1Kept b c) : Pid1Kept a c := by
  intro last found
  obtain ⟨mid, was, late⟩ := bc last found
  obtain ⟨first, origin, early⟩ := ab mid was
  exact ⟨first, origin, early.trans late⟩

/-- A change that leaves PID 1's task lookup as it was. -/
theorem of_lookup {k u : KernelData} (same : u.task? pid1 = k.task? pid1) : Pid1Kept k u :=
  fun task found => ⟨task, same ▸ found, .refl _⟩

/-- A change outside the task table. -/
theorem of_tasks {k u : KernelData} (same : u.tasks = k.tasks) : Pid1Kept k u :=
  of_lookup (by simp only [KernelData.task?, same])

/-- Replacing a task: any task other than PID 1, or PID 1 with a kept phase. -/
theorem setTask (k : KernelData) (tid : Tid) (task : Task)
    (kept : tid = pid1 → ∃ old, k.task? pid1 = some old ∧ PhaseKept old.phase task.phase) :
    Pid1Kept k (k.setTask tid task) := by
  intro new found
  rw [task?_setTask] at found
  split at found
  · rename_i same
    cases Option.some.inj found
    exact kept same
  · exact ⟨new, found, .refl _⟩

/-- Updating a task in place with a function that keeps every phase. -/
theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (kept : ∀ task, PhaseKept task.phase (f task).phase) : Pid1Kept k (k.modifyTask tid f) := by
  intro new found
  rw [task?_modifyTask] at found
  split at found
  · cases old : k.task? tid with
    | none => rw [old] at found; cases found
    | some task =>
      rw [old, Option.map_some] at found
      cases Option.some.inj found
      rename_i same
      exact ⟨task, same ▸ old, kept task⟩
  · exact ⟨new, found, .refl _⟩

end Pid1Kept

/-- The saved-context clause of `Pid1Ctx` across a kept kernel step. -/
theorem Pid1Ctx.saved_of_kept {s : KernelState} {u : KernelData} (old : Pid1Ctx s)
    (kept : Pid1Kept s.external u) (send : SendWaitNumber u) : ∀ task, u.task? pid1 = some task → SavedCtx task.phase := by
  intro task found
  obtain ⟨prev, was, phase⟩ := kept task found
  exact (old.2 prev was).of_kept phase (fun e it blocked => send e it ⟨task, found, blocked⟩)

/-- `Pid1Ctx` across a kept kernel step, given DF for the successor's user code. -/
theorem Pid1Ctx.of_kept {s u : KernelState} (old : Pid1Ctx s)
    (kept : Pid1Kept s.external u.external) (send : SendWaitNumber u.external)
    (df : Control.selected u → u.RFLAGS.DF = 0) : Pid1Ctx u :=
  ⟨df, old.saved_of_kept kept send⟩

end ProvableZdr.Gate.Proof.Coverage
