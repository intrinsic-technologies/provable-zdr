import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser

/-- Replacing backing bytes cannot make an unreadable virtual address readable. -/
theorem gateByte_none_of_backing {s u : KernelState} {backing : BackingStore}
    (ext : u.external = {s.external with backing}) {a : Nat}
    (old : gateByte s a = none) : gateByte u a = none := by
  unfold gateByte at old ⊢
  rw [ext]
  cases task : s.external.task? pid1 with
  | none => change s.external.tasks.get? pid1 = none at task; simp only [KernelData.task?,task,bind,Option.bind]
  | some t =>
    change s.external.tasks.get? pid1 = some t at task
    simp only [KernelData.task?,task,bind,Option.bind] at old ⊢
    cases space : s.external.spaces.get? t.space with
    | none => simp only [KernelData.space?,space,bind,Option.bind]
    | some sp =>
      simp only [KernelData.space?,space,Option.bind] at old ⊢
      by_cases user : AddressSpace.isUserAddress a <;> simp only [user,↓reduceIte] at old ⊢
      all_goals first | rfl | skip
      unfold AddressSpace.readByte? at old ⊢
      cases loc : sp.resolve a with
      | none => simp [loc]
      | some cell =>
        obtain ⟨m,p,o⟩ := cell
        cases perm : m.permissions.allows .read <;> simp_all

end ProvableZdr.Gate.Proof.Control
