import ProvableZdr.Gate.Contracts.Sink.WaitCopy
import ProvableZdr.Gate.Proof.AttemptDrain
import LinuxUserProofs.Process.ScheduleFrame

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls ProvableZdr.Spec.Gate

/-- The handler proof can observe the resource tables alone, or also the
source of PID 1's signal-delivery decision and the live KVM objects. -/
inductive WaitView where
  | tables
  | handler

private def handlerState (k : KernelData) :=
  (pipeTables k, k.drivers.kvm.vms, (k.task? pid1).map Task.signalPending)

def WaitView.Value : WaitView → Type
  | .tables => Std.TreeMap PipeId Pipe × OpenFileTable
  | .handler => (Std.TreeMap PipeId Pipe × OpenFileTable) × (Std.TreeMap KvmVmId Kvm.Vm) × Option Bool

def WaitView.observe : (v : WaitView) → KernelData → v.Value
  | .tables, k => pipeTables k
  | .handler, k => handlerState k

theorem WaitView.copy {k u : KernelData} (v : WaitView) (same : copyTables u = copyTables k) :
    v.observe u = v.observe k := by
  obtain ⟨files,rest⟩ := Prod.mk.inj same
  obtain ⟨tasks,vms⟩ := Prod.mk.inj rest
  cases v with
  | tables => exact files
  | handler => simp only [WaitView.observe, handlerState, KernelData.task?, files, tasks, vms] <;> rfl

theorem WaitView.setTask {k : KernelData} {t : Task} {tid : Tid} (v : WaitView) (f : Task → Task)
    (found : k.task? tid = some t) (stable : ∀ t, (f t).signalPending = t.signalPending) :
    v.observe (k.setTask tid (f t)) = v.observe k := by
  cases v with
  | tables => rfl
  | handler =>
    change (_, _, ((k.setTask tid (f t)).task? pid1).map _) = (_, _, (k.task? pid1).map _)
    rw [LinuxUserProofs.task?_setTask]
    by_cases same : tid = pid1
    · subst tid; simp [found, stable] <;> exact ⟨rfl,rfl⟩
    · simp [same] <;> exact ⟨rfl,rfl⟩

theorem WaitView.reap (v : WaitView) (k : KernelData) (pid parent : ProcessId) (f : Process → Process) :
    v.observe ((k.reapProcess pid).modifyProcess parent f) = v.observe k := by
  cases v with
  | tables => rfl
  | handler =>
    simp only [WaitView.observe, handlerState, KernelData.reapProcess, KernelData.modifyProcess, KernelData.task?,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
    cases h : k.tasks[pid1]? with
    | none => rfl
    | some t =>
      simp only [Option.map_some]
      split <;> try rfl
      split <;> rfl

end ProvableZdr.Gate.Contracts.Sink
