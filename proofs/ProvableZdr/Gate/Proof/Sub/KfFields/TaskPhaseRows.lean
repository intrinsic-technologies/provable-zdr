import ProvableZdr.Gate.Proof.Files.Caller
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

namespace Batch

/-- At an engine boundary, a user or pending-syscall row owns the CPU.
A synchronous trap has already gone through delivery. -/
structure TaskPhases (s : KernelState) : Prop where
  untrapped : ∀ tid task, s.external.task? tid = some task → ∀ trap, task.phase ≠ .trapped trap
  user : ∀ tid task, s.external.task? tid = some task → task.phase = .user →
    s.external.current = some tid
  pending : ∀ tid task entry, s.external.task? tid = some task → task.phase = .syscall entry →
    s.external.current = some tid

end Batch

namespace Sub.KfFields.TaskPhases

/-- The owner is explicit so the save and restore halves of a switch can
first establish that every row is inactive, then select an incoming task. -/
def Allowed (owner : Option Tid) (tid : Tid) : Task.Phase → Prop
  | .trapped _ => False
  | .user | .syscall _ => owner = some tid
  | _ => True

def Rows (owner : Option Tid) (k : KernelData) : Prop :=
  ∀ tid t, k.task? tid = some t → Allowed owner tid t.phase

theorem iff_rows {s : KernelState} : Batch.TaskPhases s ↔ Rows s.external.current s.external := by
  constructor
  · intro phases tid t row
    cases ph : t.phase <;> first
      | exact (phases.untrapped tid t row _ ph).elim
      | exact phases.user tid t row ph
      | exact phases.pending tid t _ row ph
      | trivial
  · intro rows
    refine ⟨?_, ?_, ?_⟩
    · intro tid t row trap ph
      simpa only [ph, Allowed] using rows tid t row
    · intro tid t row ph
      simpa only [ph, Allowed] using rows tid t row
    · intro tid t entry row ph
      simpa only [ph, Allowed] using rows tid t row

theorem Rows.tables {owner k u} (rows : Rows owner k) (tables : u.tasks = k.tasks) : Rows owner u :=
  fun tid t hit => rows tid t (by simpa only [KernelData.task?, tables] using hit)

theorem Rows.set {owner k id t} (old : Rows owner k) (valid : Allowed owner id t.phase) :
    Rows owner (k.setTask id t) := by
  intro who now row
  rw [task?_setTask] at row
  split at row
  · subst who; cases row; exact valid
  · exact old _ _ row

theorem Rows.inactive {k : KernelData} {id} (old : Rows (some id) k)
    (idle : ∀ t, k.task? id = some t → Allowed none id t.phase) : Rows none k := by
  intro who t row
  by_cases same : id = who
  · exact same ▸ idle t (same ▸ row)
  · have held := old who t row
    cases ph : t.phase <;> simp_all [Allowed]

theorem Rows.select {k owner} (old : Rows none k) : Rows owner k := by
  intro tid t row
  have held := old tid t row
  cases ph : t.phase <;> simp_all [Allowed]

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : Batch.TaskPhases s := by
  obtain ⟨select, _, t, row, user⟩ := (privconst% ProvableZdr.Gate.Proof.Files.Caller
    ProvableZdr.Gate.Proof.Files.boot_user) loaded
  apply iff_rows.mpr
  intro tid task hit
  obtain rfl := (ProcessDomain.boot loaded).onlyTask tid task hit
  cases Option.some.inj (row.symm.trans hit)
  simpa only [user, Allowed] using select

theorem network {s u sock event es} (old : Batch.TaskPhases s)
    (edge : Engine.step P s (.network sock event) = .next u es) : Batch.TaskPhases u := by
  obtain ⟨tables, _, _, current, _⟩ := network_child_tables edge
  exact iff_rows.mpr (current ▸ (iff_rows.mp old).tables tables)

end Sub.KfFields.TaskPhases
end ProvableZdr.Gate.Proof
