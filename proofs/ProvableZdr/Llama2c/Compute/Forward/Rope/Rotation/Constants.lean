import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine
import ProvableZdr.Llama2c.Musl.Libm.Frozen

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 12000

noncomputable abbrev trig := Musl.Libm.placement Img.link "sincosf"

/-- The range-reduction constants and both polynomial tables use the same two
read-only pages as powf. Their alignment is checked against the linked addresses. -/
theorem constants {m : KernelData} (pages : ∀ (a : BitVec 64) (k : Nat),
    0x413000 ≤ a.toNat → a.toNat+k ≤ 0x415000 → Readable m a k) : Musl.Libm.Sincosf.Constants trig m := by
  have polys (xs : List (BitVec 64)) (fits : xs.all (fun a => 0x413000 ≤ a.toNat && a.toNat+8 ≤ 0x415000) = true) :
      ∀ a ∈ xs, Readable m a 8 := by
    intro a ha
    have mem := List.all_eq_true.mp fits a ha
    simp only [Bool.and_eq_true,decide_eq_true_eq] at mem
    exact pages a 8 mem.1 mem.2
  constructor
  · exact polys _ (by decide +kernel)
  · exact polys _ (by decide +kernel)
  · constructor <;> exact pages _ _ (by decide +kernel) (by decide +kernel)
  all_goals first | exact pages _ _ (by decide +kernel) (by decide +kernel) | decide +kernel

theorem returnsBelowLimit : ∀ i ∈ [34,38,53,58,65,73,79,97,101,108,124,127,130],
    (trig.pc Img.Fn.sincosf.code i).toNat < Memory.userLimit := by
  have checks : [34,38,53,58,65,73,79,97,101,108,124,127,130].all
      (fun i => (trig.pc Img.Fn.sincosf.code i).toNat < Memory.userLimit) = true := by decide +kernel
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp checks i hi)

end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
