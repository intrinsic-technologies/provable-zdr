import P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution.Routine
import P256.Proofs.Program.Stack
import P256.Proofs.Program.Code

set_option autoImplicit false

namespace P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
  X86Proofs.Refine X86Proofs.PreVMRefine Prelude P256.Proofs.Program P256.Spec.Program P256.Spec.Program.Routines


theorem disjoint_intervals {a b : MemoryRegion} (ha : 0 < a.size) (hb : 0 < b.size)
    (h : a.Disjoint b) : a.start + a.size ≤ b.start ∨ b.start + b.size ≤ a.start := by
  by_cases hab : a.start ≤ b.start
  · have hn := h b.start
    simp only [MemoryRegion.Contains] at hn
    omega
  · have hn := h a.start
    simp only [MemoryRegion.Contains] at hn
    omega

variable [Bindings] {s : RamState} {boundary : ReturnBoundary}

end P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution
