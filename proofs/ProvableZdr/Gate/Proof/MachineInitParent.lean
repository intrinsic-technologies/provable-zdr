import ProvableZdr.Gate.Proof.ProcessDomain

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The namespace init process has no parent thread inside the namespace. -/
def InitParent (k : KernelData) : Prop :=
  ∀ group, k.process? .namespaceInit = some group → group.parentThread = none

theorem InitParent.of_processes {k u : KernelData} (old : InitParent k)
    (groups : u.processes = k.processes) : InitParent u := by
  intro p found
  exact old p (by simpa only [KernelData.process?, groups] using found)

theorem InitParent.of_records {k u : KernelData} (old : InitParent k)
    (rows : ∀ p, u.process? .namespaceInit = some p →
      ∃ before, k.process? .namespaceInit = some before ∧ p.parentThread = before.parentThread) :
    InitParent u := by
  intro p found
  obtain ⟨prior, was, same⟩ := rows p found
  exact same.trans (old prior was)

/-- A valid parent would belong to a different process. At boot and before a fork,
the only task is the namespace init's own leader. -/
theorem InitParent.of_singleton {k : KernelData} (domain : ProcessDomain k none)
    (valid : k.processesValid = true)
    (init : ∀ t, k.task? pid1 = some t → t.process = .namespaceInit) : InitParent k := by
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨by
    rintro ⟨a⟩ ⟨b⟩ eq
    simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
    exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩
  intro group found
  unfold KernelData.processesValid at valid
  simp only [Bool.and_eq_true] at valid
  have row := List.all_eq_true.mp valid.2 (.namespaceInit, group)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at row
  have owner := row.2
  cases parent : group.parentThread with
  | none => rfl
  | some tid =>
    rw [parent] at owner
    cases task : k.task? tid with
    | none => simp [task] at owner
    | some t =>
      have member : tid ∈ k.tasks :=
        Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some task)
      obtain rfl : tid = pid1 := by simpa using domain.task tid member
      simp [task, init t task] at owner

end ProvableZdr.Gate.Proof.Procs
