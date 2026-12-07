import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistorySignals
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.DefaultChildSignal
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

private theorem store_processes {k u : KernelData} (edits : StoreEdits k u) : u.processes = k.processes := by
  induction edits with
  | refl | backing => rfl
  | trans _ _ first second => exact second.trans first
  | page copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copied
    rfl

theorem update {k : KernelData} (old : DefaultChildSignal k) (pid : ProcessId) (f : Process → Process)
    (kept : ∀ p, (f p).signalActions = p.signalActions) : DefaultChildSignal (k.modifyProcess pid f) := by
  intro p row
  rw [Procs.process?_modifyProcess] at row
  split at row
  · rename_i eq
    subst pid
    obtain ⟨pre,was,rfl⟩ := Option.map_eq_some_iff.mp row
    exact (kept pre).trans (old pre was)
  · exact old p row

theorem reap {k : KernelData} (old : DefaultChildSignal k) (pid : ProcessId) :
    DefaultChildSignal (k.reapProcess pid) := by
  intro p hit
  change (k.processes.erase pid)[ProcessId.namespaceInit]? = some p at hit
  rw [Std.TreeMap.getElem?_erase] at hit
  split at hit
  · contradiction
  · exact old p hit

private instance : Sub.KfFields.RetryWalk.Property DefaultChildSignal where
  tables old _ _ _ _ _ groups := old.of_processes groups
  task old _ _ _ _ := old.of_processes rfl
  stores old edits := old.of_processes (store_processes edits)
  queue _ _ old := old.of_processes rfl
  fatal kpid proc status members old := old.schedule_rows (ScheduleRows.group_exit _ kpid proc status members)
  reap pid parent total old := update (reap old pid) parent _ (fun _ => rfl)
  grow _ old := by unfold StackGrowth.grow; split <;> exact old.of_processes rfl

/-- The parent disposition survives any retry, including a reap and the release of
the retried wait's file references. -/
theorem resume {s u : KernelState} {tid a es} (old : DefaultChildSignal s.external) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid a) = .next u es) : DefaultChildSignal u.external :=
  Sub.KfFields.RetryWalk.preserve mi old step

end ProvableZdr.Gate.Proof.Extra.KernelStop.DefaultChildSignal
