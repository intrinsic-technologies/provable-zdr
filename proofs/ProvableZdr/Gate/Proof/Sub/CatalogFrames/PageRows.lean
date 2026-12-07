import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationResume
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationStep
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

/-! # Page rows: a reply to a child keeps `KernelFrame.ParentIsolation`

`ChildReplyIsolation` (`Sub/PhaseWindows/ParentIsolationStep.lean`) reduced to one
obligation per child syscall row (`RowIso`) and one per exit stage (`ExitIso`). The completion,
the clone start and the assembly are proved here.

Used inside the induction (an `InvariantExtra` field): no `Machine.Invariant`,
`Invariant.sourceFacts` or `Row.holds` in this file or its imports.

Why page rows and not the catalog frames: `Sub.CatalogFrames.catalogHandlerFrames` projects only
the tty, the files, the pipes and the open descriptions (`Quiet.HandlerTables`); no catalog frame
states the spaces, the backing store or the task spaces, so no row's page origins follow by
projection. Each row carries `IsolationProof.Isolated` (the isolation and the page
bounds, `Sub/ExecIsolation/IsolationResume.lean`) through the actual handler. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame
open Sub.ExecIsolation.IsolationProof

/-- The child's syscall numbers (`ChildCalls.pending_number`). -/
abbrev childNumbers : List Nat := childGateNumbers ++ Llama2c.allowedNumbers

/-- A child's handler for one of `numbers` keeps the isolation and the page bounds. -/
def RowIso (numbers : List Nat) : Prop :=
  ∀ {h s w answers tid r} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → PrefixData s.external → tid ≠ pid1 →
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ numbers →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    Isolated s.external → Isolated r.kernel

/-- A child's exit stage keeps the isolation and the page bounds. -/
def ExitIso : Prop :=
  ∀ {h s w answers tid task work r}, Invariant installed h s w → MachineInv s →
    PrefixData s.external → s.external.current = some tid → tid ≠ pid1 →
    s.external.task? tid = some task → task.phase = .exiting work →
    Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
    Isolated s.external → Isolated r.kernel

/-- Two row sets combine. -/
theorem RowIso.append {xs ys : List Nat} (left : RowIso xs) (right : RowIso ys) : RowIso (xs ++ ys) := by
  intro h s w answers tid r call inv mi pk child pending member ran old
  rcases List.mem_append.mp member with a | b
  · exact left call inv mi pk child pending a ran old
  · exact right call inv mi pk child pending b ran old

/-- A row set covers another. -/
theorem RowIso.mono {xs ys : List Nat} (rows : RowIso ys) (sub : ∀ n ∈ xs, n ∈ ys) : RowIso xs :=
  fun call inv mi pk child pending member ran old =>
    rows call inv mi pk child pending (sub _ member) ran old

/-- The completion after a handler or an exit stage: signal delivery and the return edit tasks,
processes and the selection only (`Stored`), and keep every task's space (`ChildKept`). -/
theorem completion_keeps {k u : KernelData} (stored : Stored k u) (kept : ChildKept k u) : Keeps k u := by
  have spaces : u.spaces = k.spaces := by
    have := congrArg KernelData.spaces stored.fields; exact this
  have files : u.fileSystem = k.fileSystem := by
    have := congrArg KernelData.fileSystem stored.fields; exact this
  have backing : u.backing = k.backing := by
    have := congrArg KernelData.backing stored.fields; exact this
  refine Keeps.same (.of_frame (.of_tables spaces files ?_
    (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm)))
    (by change u.spaces.get? ⟨0⟩ = k.spaces.get? ⟨0⟩; rw [spaces])
  intro tid t found
  obtain ⟨old, was, keeps⟩ := kept.tasks tid t found
  exact ⟨old, was, keeps.1.symm⟩

/-- **`ChildReplyIsolation`** from the child rows and the exit stages. -/
theorem childReplyIsolation_of (rows : RowIso childNumbers) (exit : ExitIso) :
    Sub.PhaseWindows.ChildReplyIsolation := by
  intro h s w answers u es inv mi pk cur iso step
  have start : Isolated s.external := ⟨iso, mi.peerPages.2⟩
  suffices done_ : Isolated u.external from done_.1
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ after =>
    have child : tid ≠ pid1 := by
      rintro rfl
      exact cur (pendingSyscall_lookup call).1
    have handler := rows call inv mi pk child pending (mi.childCalls.pending_number child call) ran start
    exact (completion_keeps stored after.child).apply handler
  | @exit tid task work r current found phase ran _ _ _ _ stored _ _ after =>
    have child : tid ≠ pid1 := by
      rintro rfl
      exact cur current
    exact (completion_keeps stored after.child).apply
      (exit inv mi pk current child found phase ran start)
  | start _ found phase => exact (pk.noStarting _ _ _ _ found phase).elim

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
