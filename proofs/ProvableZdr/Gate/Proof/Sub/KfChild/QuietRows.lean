import ProvableZdr.Gate.Proof.Sub.KfChild.SigQuiet
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedReply

/-! # Quiet rows across a reply

`RowQuiet k q` is `CalmRow k q` without the `SIGKILL` exemption: an active task of row `q` in an
undecided group has no pending signal. A reached state's engine rows are quiet
(`RowQuiet.source`, from `source_engine_quiet`), and the reply step carries the rows it does not
own from the source:

* `RowQuiet.of_sig`: a `SigStep` keeps every row other than PID 1's and the owner's;
* `RowFrame`: a step that keeps each row's group, exit work and pending test and creates no
  undecided group keeps every row.

`engineQuiet_of_rows` assembles `EngineQuiet` from a calm row for each active engine row. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.KfSigkill

/-- Row `q` of `k`: an active task in an undecided group has no pending signal. -/
def RowQuiet (k : KernelData) (q : Tid) : Prop :=
  ∀ t p, k.task? q = some t → k.process? t.process = some p → t.exitWork = none →
    p.groupExit = none → t.signalPending = false

theorem RowQuiet.calm {k : KernelData} {q : Tid} (h : RowQuiet k q) : CalmRow k q :=
  fun t p found group active live _ => h t p found group active live

/-- An engine row of a reached state is quiet. -/
theorem RowQuiet.source {s : KernelState} (mi : MachineInv s) {q : Tid} (child : q ≠ pid1)
    (engine : childExecutable s q = some 4) : RowQuiet s.external q :=
  fun _ _ found group active live => source_engine_quiet mi child engine found group active live

/-- `calmRow_sigStep` for `RowQuiet`: a `SigStep` keeps the rows other than PID 1's and the
owner's. -/
theorem RowQuiet.of_sig {owner : Tid} {k u : KernelData} {q : Tid} (source : RowQuiet k q)
    (sig : SigStep owner k u) (q_pid1 : q ≠ pid1) (q_owner : q ≠ owner) : RowQuiet u q := by
  intro t p found group active live
  obtain ⟨oldTask, was⟩ := Option.isSome_iff_exists.mp (sig.back q (by simp [found]))
  have process := sig.process q t oldTask found was
  have finalPresent : (u.process? oldTask.process).isSome := by
    simpa [process] using congrArg Option.isSome group
  obtain ⟨oldProc, oldGroup⟩ := Option.isSome_iff_exists.mp (sig.backGroup oldTask.process finalPresent)
  have oldGroupExit : oldProc.groupExit = none := by
    cases oldExit : oldProc.groupExit with
    | none => rfl
    | some st =>
      have decided := sig.decided oldTask.process st (by simp [oldGroup, oldExit]) finalPresent
      rw [← process, group, Option.bind_some, live] at decided
      simp at decided
  have oldWork : oldTask.exitWork = none := by
    cases work : oldTask.exitWork with
    | none => rfl
    | some w =>
      have := sig.exiting q t oldTask found was (by simp [work])
      simp [active] at this
  have oldQuiet := source oldTask oldProc was oldGroup oldWork oldGroupExit
  exact (privconst% ProvableZdr.Gate.Proof.Sub.KfChild.SigQuiet
    ProvableZdr.Gate.Proof.Sub.KfChild.quiet_task_of_sigStep)
    sig q_pid1 q_owner found was process group live oldQuiet

/-- A step that keeps, for every task, its group, its exit work and its pending test, and whose
undecided groups were present and undecided before. -/
structure RowFrame (k u : KernelData) : Prop where
  tasks : ∀ q t, u.task? q = some t → ∃ old, k.task? q = some old ∧ old.process = t.process ∧
    old.exitWork = t.exitWork ∧ old.signalPending = t.signalPending
  groups : ∀ pid p, u.process? pid = some p → p.groupExit = none →
    ∃ old, k.process? pid = some old ∧ old.groupExit = none

namespace RowFrame

theorem refl (k : KernelData) : RowFrame k k :=
  ⟨fun _ t found => ⟨t, found, rfl, rfl, rfl⟩, fun _ p found live => ⟨p, found, live⟩⟩

theorem trans {k m u : KernelData} (a : RowFrame k m) (b : RowFrame m u) : RowFrame k u := by
  refine ⟨fun q t found => ?_, fun pid p found live => ?_⟩
  · obtain ⟨mid, was, p1, w1, s1⟩ := b.tasks q t found
    obtain ⟨old, prior, p2, w2, s2⟩ := a.tasks q mid was
    exact ⟨old, prior, p2.trans p1, w2.trans w1, s2.trans s1⟩
  · obtain ⟨mid, was, l1⟩ := b.groups pid p found live
    exact a.groups pid mid was l1

/-- A row frame keeps every quiet row. -/
theorem rows {k u : KernelData} (frame : RowFrame k u) {q : Tid} (old : RowQuiet k q) :
    RowQuiet u q := by
  intro t p found group active live
  obtain ⟨o, was, process, work, pending⟩ := frame.tasks q t found
  obtain ⟨g, prior, gLive⟩ := frame.groups _ p group live
  rw [← pending]
  exact old o g was (by rw [process]; exact prior) (work.trans active) gLive

theorem of_views {k u : KernelData}
    (tasks : ∀ q, (u.task? q).map taskSignalView = (k.task? q).map taskSignalView)
    (processes : ∀ q, (u.process? q).map processSignalView = (k.process? q).map processSignalView) :
    RowFrame k u := by
  refine ⟨fun q t found => ?_, fun pid p found live => ?_⟩
  · have eq := tasks q
    rw [found, Option.map_some] at eq
    obtain ⟨b, before, view⟩ := Option.map_eq_some_iff.mp eq.symm
    obtain ⟨process, work, pending, wake, mask⟩ :
        b.process = t.process ∧ b.exitWork = t.exitWork ∧ b.pendingSignals = t.pendingSignals ∧
        b.sharedSignalWake = t.sharedSignalWake ∧ b.blockedSignals = t.blockedSignals := by
      simpa only [taskSignalView, Prod.mk.injEq] using view
    refine ⟨b, before, process, work, ?_⟩
    simp only [Task.signalPending, Task.unblockedSignals, wake, pending, mask]
  · have eq := processes pid
    rw [found, Option.map_some] at eq
    obtain ⟨g, prior, view⟩ := Option.map_eq_some_iff.mp eq.symm
    obtain ⟨_, exiting, _⟩ :
        g.sharedPending = p.sharedPending ∧ g.groupExit = p.groupExit ∧
          g.leaderExitStatus = p.leaderExitStatus := by
      simpa only [processSignalView, Prod.mk.injEq] using view
    exact ⟨g, prior, exiting.trans live⟩

theorem of_setter {k u : KernelData} (frame : SetterFrame k u) : RowFrame k u :=
  of_views frame.tasks frame.processes

theorem of_tables {k u : KernelData} (tasks : u.tasks = k.tasks) (processes : u.processes = k.processes) :
    RowFrame k u :=
  of_views (fun q => by simp only [KernelData.task?, tasks])
    (fun q => by simp only [KernelData.process?, processes])

/-- A task update that keeps the task's group, exit work and pending test. -/
theorem setTask {k : KernelData} {tid : Tid} {old : Task} (found : k.task? tid = some old)
    (new : Task) (process : new.process = old.process) (work : new.exitWork = old.exitWork)
    (pending : new.signalPending = old.signalPending) : RowFrame k (k.setTask tid new) := by
  refine ⟨fun q t hit => ?_, fun pid p hit live => ⟨p, hit, live⟩⟩
  rw [task?_setTask] at hit
  split at hit
  · rename_i same
    subst q
    cases hit
    exact ⟨old, found, process.symm, work.symm, pending.symm⟩
  · exact ⟨t, hit, rfl, rfl, rfl⟩

end RowFrame

/-- Every row other than PID 1's and `owner`'s that is quiet at `k` is quiet at `u`. -/
def KeepsExcept (owner : Tid) (k u : KernelData) : Prop :=
  ∀ q, q ≠ pid1 → q ≠ owner → RowQuiet k q → RowQuiet u q

namespace KeepsExcept

theorem refl (owner : Tid) (k : KernelData) : KeepsExcept owner k k := fun _ _ _ h => h

theorem trans {owner : Tid} {k m u : KernelData} (a : KeepsExcept owner k m)
    (b : KeepsExcept owner m u) : KeepsExcept owner k u :=
  fun q p o h => b q p o (a q p o h)

theorem of_sig {owner : Tid} {k u : KernelData} (sig : SigStep owner k u) : KeepsExcept owner k u :=
  fun _ p o h => h.of_sig sig p o

theorem of_frame {owner : Tid} {k u : KernelData} (frame : RowFrame k u) : KeepsExcept owner k u :=
  fun _ _ _ h => frame.rows h

end KeepsExcept

/-- `EngineQuiet` from a calm row for every active engine row of `u`. -/
theorem engineQuiet_of_rows {u : KernelState}
    (rows : ∀ q t, q ≠ pid1 → u.external.task? q = some t → childExecutable u q = some 4 →
      t.exitWork = none → CalmRow u.external q) : EngineQuiet u :=
  quiet_of_calm fun q engine t p found group active live clean =>
    rows q t engine.1 found engine.2 active t p found group active live clean

/-! ## Completion helpers -/

/-- The completion of a non-restoring call is a `SigStep` for some owner. -/
theorem completion_sig {s u : KernelState} {tid : Tid} {r : Syscalls.Result} {es}
    (ready : Files.DeliveryReady r.kernel) (noRestore : ∀ c f, r.outcome ≠ .restores c f)
    (done : Engine.completeSyscall P s tid r = .next u es) :
    ∃ owner, SigStep owner r.kernel u.external := by
  cases out : r.outcome with
  | executes e sp => exact completeSyscall_exec_sig ready out done
  | restores c f => exact absurd out (noRestore c f)
  | returns v =>
    exact ⟨tid, completeSyscall_ready_sig ready (fun e sp h => by rw [out] at h; cases h)
      noRestore done⟩
  | blocked =>
    exact ⟨tid, completeSyscall_ready_sig ready (fun e sp h => by rw [out] at h; cases h)
      noRestore done⟩
  | exits =>
    exact ⟨tid, completeSyscall_ready_sig ready (fun e sp h => by rw [out] at h; cases h)
      noRestore done⟩

/-- An exiting outcome leaves the caller's row with exit work (`ReadWaitsReply`, copied). -/
theorem exiting_of_exits {s u : KernelState} {tid es} {r : Syscalls.Result} {t : Task}
    (out : r.outcome = .exits) (step : Engine.completeSyscall P s tid r = .next u es)
    (row : r.kernel.task? tid = some t) : t.exitWork.isSome = true := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i allowed
  cases work : t.exitWork <;> simp_all

/-- An executing outcome delivers to the selected task, which is in the caller's group; under
`DeliveryCalm` its row is calm. -/
theorem exec_calm (deliveryCalm : DeliveryCalm) {s u : KernelState} {tid es ip sp}
    {r : Syscalls.Result} (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .executes ip sp)
    (step : Engine.completeSyscall P s tid r = .next u es) :
    ∃ q caller before, r.kernel.current = some q ∧ r.kernel.task? q = some caller ∧
      s.external.task? tid = some before ∧ caller.process = before.process ∧
      CalmRow u.external q := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i q caller before current selected found
  split at step
  · contradiction
  · rename_i same
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false] at same
    refine ⟨q, caller, before, current, ?_, found, same.1, ?_⟩
    · simpa only [KernelData.currentTask?, current, Option.bind_some] using selected
    · exact deliveryCalm P _ u q r.events es _ _ ready step

end ProvableZdr.Gate.Proof.Sub.KfChild
