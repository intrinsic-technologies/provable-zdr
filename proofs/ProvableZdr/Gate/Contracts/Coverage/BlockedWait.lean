import ProvableZdr.Gate.Proof.ParentProcess
import LinuxUserProofs.Step.Tasks

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A blocked lookup identifies the task, its original entry and the actual wait reason. -/
def WaitingAt (k : KernelData) (tid : Tid) (entry : SyscallEntry) (wait : Wait) : Prop :=
  ∃ task, k.task? tid = some task ∧ task.phase = .blocked entry wait

/-- A kernel transition may end a wait, but every surviving wait has its original entry and reason. -/
def WaitsKept (k u : KernelData) : Prop :=
  ∀ tid entry wait, WaitingAt u tid entry wait → WaitingAt k tid entry wait

theorem WaitsKept.refl (k : KernelData) : WaitsKept k k := fun _ _ _ h => h

theorem WaitsKept.trans {k v u : KernelData} (a : WaitsKept k v) (b : WaitsKept v u) :
    WaitsKept k u := fun id entry wait row => a id entry wait (b id entry wait row)

theorem WaitsKept.same {k u : KernelData} (eq : u.tasks = k.tasks) : WaitsKept k u := by
  intro id entry wait row
  simpa only [WaitingAt, KernelData.task?, eq] using row

theorem WaitsKept.setTask {k : KernelData} {id : Tid} {before after : Task}
    (found : k.task? id = some before)
    (phase : ∀ e w, after.phase = .blocked e w → before.phase = .blocked e w) :
    WaitsKept k (k.setTask id after) := by
  rintro q e w ⟨task, got, blocked⟩
  rw [task?_setTask] at got
  split at got
  · subst q
    cases got
    exact ⟨before, found, phase e w blocked⟩
  · exact ⟨task, got, blocked⟩

theorem WaitsKept.modifyTask (k : KernelData) (id : Tid) (f : Task → Task)
    (phase : ∀ t e w, (f t).phase = .blocked e w → t.phase = .blocked e w) :
    WaitsKept k (k.modifyTask id f) := by
  rintro q e w ⟨task, got, blocked⟩
  rw [task?_modifyTask] at got
  split at got
  · subst q
    obtain ⟨prior, found, rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨prior, found, phase prior e w blocked⟩
  · exact ⟨task, got, blocked⟩

/-- A vsock send may advance its iterator while retaining the entry of the scalar write. -/
def SendWaitNumber (k : KernelData) : Prop :=
  ∀ entry it, WaitingAt k pid1 entry (.socket (.vsock (.send it))) →
    (Engine.syscallNumber entry.context).toNat = 1

theorem SendWaitNumber.of_kept {k u : KernelData} (old : SendWaitNumber k)
    (frame : WaitsKept k u) : SendWaitNumber u :=
  fun entry it waiting => old entry it (frame _ _ _ waiting)

end ProvableZdr.Gate.Proof.Coverage
