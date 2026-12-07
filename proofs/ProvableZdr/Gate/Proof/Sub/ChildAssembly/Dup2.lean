import ProvableZdr.Gate.Proof.Sub.ChildFit.Release
import ProvableZdr.Gate.Proof.Sub.ChildFit.Pieces

/-!
# Piece E: the child's `dup2` emits no socket output and keeps the NSM log

`dup2` 33 of a gate child reads its descriptor table, the descriptor limit, both descriptors and
at most one answer (`DescriptorReplacement.Choice.read`). When it installs, it writes the caller's
descriptor table and releases the description the new descriptor held
(`KernelData.releaseOpenFileChecked`). That description may be the child's copy of the session
socket. The caller's table is not `T` (PID 1's, `Fit.table`), so the write keeps `T`, and `T`
still names every socket description, so the release emits nothing (`release_checked`).

The install is computed from the kernel the call read first, so the walk runs in `CalmFrom`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Sub.ChildFit
open LinuxUser.Syscalls.Files

variable {T : FileTableId}

namespace Dup2Walk

/-! ## Reads -/

theorem map {α β : Type} {op : SysM α} (f : α → β) (calm : Calm T op) : Calm T (f <$> op) := by
  intro ctx v last held ran
  rw [StateT.run_map] at ran
  cases inner : op.run ctx with
  | error stop => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact calm held inner

theorem descriptor (kernel : KernelData) (table : FileTable) (n : DescriptorNumber) :
    Calm T (descriptorContext? kernel table n) := by
  unfold descriptorContext?
  repeat' calm_step

theorem limit (resource : Nat) : Calm T (resourceLimit resource) := by
  unfold resourceLimit
  repeat' first | exact Calm.process | exact Calm.required _ _ | calm_step

theorem choice (table : FileTable) (ceiling : Option Nat) (n : DescriptorNumber) (shared : Bool) :
    Calm T (DescriptorReplacement.Choice.read table ceiling n shared) := by
  unfold DescriptorReplacement.Choice.read
  repeat' calm_step

/-! ## Steps from the first kernel -/

/-- The selected task's table is not `T`. -/
theorem task_bind {o : KernelData} {α : Type} {f : Task → SysM α}
    (next : ∀ t, t.fileTable ≠ T → CalmFrom T o (f t)) : CalmFrom T o (getCurrentTask >>= f) := by
  intro origin ctx v last held prior ran
  obtain ⟨t, mid, first, rest⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := run_getCurrentTask first
  have other : t.fileTable ≠ T := by
    unfold KernelData.currentTask? at found
    cases cur : mid.kernel.current with
    | none => rw [cur] at found; cases found
    | some tid =>
      rw [cur] at found
      exact held.table cur found
  exact next t other origin held prior rest

/-- A transition lifted from `Except` whose every result carries a fact. -/
theorem effect_bind {o : KernelData} {β : Type} (r : Except Stop (Syscalls.Effect × List Event))
    (f : Syscalls.Effect × List Event → SysM β)
    (frame : ∀ e es, r = .ok (e, es) → Fit T e.kernel ∧ Keeps T o e.kernel ∧ Silent es)
    (next : ∀ e es, Fit T e.kernel → Keeps T o e.kernel → Silent es → CalmFrom T o (f (e, es))) :
    CalmFrom T o (liftM r >>= f) := by
  intro origin ctx v last held prior ran
  cases r with
  | error err => cases ran
  | ok pair =>
    obtain ⟨e, es⟩ := pair
    obtain ⟨fe, ke, se⟩ := frame e es rfl
    exact next e es fe ke se origin held prior ran

/-- The events appended, then the effect's kernel set. -/
theorem finish {o : KernelData} (e : Syscalls.Effect) (es : List Event) (fe : Fit T e.kernel)
    (ke : Keeps T o e.kernel) (se : Silent es) :
    CalmFrom T o (do
      modify fun ctx => { ctx with events := ctx.events ++ es }
      applyEffect e) := by
  intro _ ctx v last _ _ ran
  cases ran
  exact ⟨fe, ke, es, rfl, se⟩

/-- The replacement: the caller's table (not `T`) gains the entry, and the description the new
descriptor held is released silently. -/
theorem effect_frame {o k : KernelData} {caller : Task} {table : FileTable}
    {ceiling : Option Nat} {shared : Bool} {old : DescriptorContext k table}
    {replaced : Option (DescriptorContext k table)} {n : DescriptorNumber} {closeOnExec : Bool}
    (choice : DescriptorReplacement.Choice table ceiling n shared) (fit : Fit T k)
    (prior : Keeps T o k) (other : caller.fileTable ≠ T) (e : Syscalls.Effect) (es : List Event)
    (ran : DescriptorReplacement.effectE k caller old replaced n closeOnExec choice = .ok (e, es)) :
    Fit T e.kernel ∧ Keeps T o e.kernel ∧ Silent es := by
  have keeps := Keeps.modifyFileTable (T := T) k caller.fileTable
    (·.insert n { openFileId := old.entry.openFileId, closeOnExec }) other
  have installed := fit.same keeps rfl
  cases choice with
  | installed _ | installedAfterAnswer _ =>
    unfold DescriptorReplacement.effectE DescriptorReplacement.installE at ran
    cases replaced with
    | none =>
      cases ran
      exact ⟨installed, prior.trans keeps, Silent.nil⟩
    | some gone =>
      dsimp only at ran
      cases rel : (k.modifyFileTable caller.fileTable
          (·.insert n { openFileId := old.entry.openFileId, closeOnExec })).releaseOpenFileCheckedE
          gone.entry.openFileId with
      | error err => rw [rel] at ran; cases ran
      | ok pair =>
        obtain ⟨u, more⟩ := pair
        rw [rel] at ran
        cases ran
        obtain ⟨fu, ku, _, rfl⟩ := release_checked installed rel
        exact ⟨fu, prior.trans (keeps.trans ku), Silent.nil⟩
  | growthFailed _ _ | busy _ =>
    unfold DescriptorReplacement.effectE at ran
    cases ran
    exact ⟨fit, prior, Silent.nil⟩

/-! ## The handler -/

theorem replacement (oldDescriptor newDescriptor : DescriptorNumber) (closeOnExec : Bool) :
    Calm T (DescriptorReplacement.execute oldDescriptor newDescriptor closeOnExec) := by
  refine CalmFrom.calm fun o => ?_
  rw [DescriptorReplacement.execute_eq]
  unfold DescriptorReplacement.executeE
  refine CalmFrom.getContext _ fun c fitc prior => ?_
  dsimp only
  repeat' first
    | (refine task_bind fun caller other => ?_)
    | (refine effect_bind _ _ (fun e es ran => effect_frame _ fitc prior (by assumption) e es ran)
        fun e es fe ke se => ?_)
    | exact finish _ _ (by assumption) (by assumption) (by assumption)
    | (refine CalmFrom.seq (CalmFrom.of_calm ?_) fun _ => ?_)
    | (apply CalmFrom.branch)
    | (apply CalmFrom.of_calm; first | exact Calm.ret _ | exact Calm.stop _)
    | exact Calm.table
    | exact Calm.current
    | exact limit _
    | exact descriptor _ _ _
    | exact choice _ _ _ _
    | calm_step
    | split
    | (dsimp only)

theorem execute (arguments : Dup2.Arguments) : Calm T (Dup2.execute arguments) := by
  unfold Dup2.execute
  repeat' first
    | exact replacement _ _ _
    | exact Calm.table
    | exact descriptor _ _ _
    | calm_step

end Dup2Walk

/-- Piece E, from `DispatchCalm` and `FitAt`. -/
theorem dup2Piece (calmTail : DispatchCalm) (fitAt : FitAt) : Dup2Piece := by
  intro held h s w tid answers r call inv mi child gateClass selected pending number ran
  obtain ⟨init, initFound, fit⟩ := fitAt held inv mi child selected
  rw [number] at ran
  have which : catalog.lookup 33 = some (Handler.returning fun raw =>
      Dup2.execute (Dup2.Arguments.decode raw)) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  dsimp only at ran
  exact Calm.result (calmTail _ _ (Dup2Walk.map _ (Dup2Walk.execute _))) fit ran

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
