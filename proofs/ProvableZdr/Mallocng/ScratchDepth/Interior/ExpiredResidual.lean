import LinuxUserProofs.VM.TimerExpiry
import X86Proofs.VM.Instrs

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem tail_local {cm : CodeMap} {n m} {ops : Ops (OpOn KernelData) n m} {body : Body KernelData m}
    (h : ExpiryLocal cm (ops.append body)) : ExpiryLocal cm body := by
  induction ops with
  | nil => exact h
  | letOp _ _ _ ih => exact ih h.2.2

/-- Locality checked once for a whole block applies to the residual body
    at every instruction boundary, including the pre-RET boundary. -/
theorem residual_local {cm : CodeMap} {n} {is : InstrsOn KernelData Target Target.sig n}
    (body : ExpiryLocal cm is.block) (i : Nat) : ExpiryLocal cm (is.drop i).2.block := by
  induction is generalizing i with
  | last => cases i <;> exact body
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact body
    | succ i => exact ih (tail_local body) i

end ProvableZdr.Mallocng.ScratchDepth.Interior
