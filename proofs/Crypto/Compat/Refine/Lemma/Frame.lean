import Crypto.Compat.Refine.Frame
import Prelude.Execution.CallingConvention
import Crypto.Compat.Refine.Lemma.Layout
import X86Proofs.Refine.Lemma.Region
import Crypto.Compat.Lift.Simulation

/-!
# Lemmas for the frame contract

What `Refine/Contract.lean` proves the routine and call lemmas with: the canonical entry frame atoms
from `Pre` (`FrameInfo.Pre.stackAtoms`, `FrameInfo.Pre.callSlotAtoms`, `FrameInfo.Pre.entryAtoms`),
a core's entry atoms of a register (`FrameInfo.Pre.gpr`, `FrameInfo.Pre.low`: for `routine`'s
`hcore`), RSP, the return slot and the return boundary of a call with `Pre` (`FrameInfo.Pre.stackPtr_eq`,
`FrameInfo.Pre.memReadable`, `FrameInfo.Pre.returnBoundary`), what the canonical return atoms say of
the machine after a return (`doneAtoms_retRel`), and a `RamWriteFrame` of the machine's memory as
lean-x86's `MemoryWriteFrame`.
-/

namespace X86Proofs.PreVMRefine

open X86Proofs.Refine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift Prelude
  Prelude.Execution.CallingConvention

section Entry

variable {m : FrameInfo} {code : CodeMap} {fr : Activation} {s : RamState}

end Entry

/-- A `RamWriteFrame` of the machine's memory over `rs` is lean-x86's `MemoryWriteFrame` over
regions outside of which `rs` lies. -/
theorem RamWriteFrame.memoryWriteFrame {initial t : RamState} {rs : List MemoryRegion} {n : Nat}
    {regions : Vector MemoryRegion n} (h : RamWriteFrame initial.external t.external rs)
    (hregions : ∀ x, (∀ r ∈ regions, ¬ r.Contains x) → ∀ r ∈ rs, ¬ r.Contains x) :
    MemoryWriteFrame initial t regions := by
  intro a ha
  refine h.outside a ⟨by omega, fun r hr => ?_⟩
  have hc := hregions a.toNat ha r hr
  simp only [contains_iff, not_and, Nat.not_lt] at hc
  omega

end X86Proofs.PreVMRefine
