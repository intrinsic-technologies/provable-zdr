import Hkdf.Proofs.Common.Memory.Copy

namespace Hkdf.Proofs.NewExpand.Expand
open Hkdf.Spec.Program X86 X86.Machine X86.UserProcess X86Proofs

/-- The selected states and exact REP count of an indirect memcpy call, including the pushed continuation. -/
def CopyInvocation [Bindings] (boundary : ReturnBoundary) (s t : RamState) (src dst : BitVec 64)
    (size reserve : Nat) : Prop :=
  ∃ c, Advances boundary 1 s c ∧ MemWritable s (pushAddr s) 8 ∧ stackPtr c = pushAddr s ∧
    Common.Machine.CalleePre c boundary 0x2000dd60 size size reserve ∧
    c.regValue .rdx = BitVec.ofNat 64 size ∧ c.regValue .rsi = src ∧ c.regValue .rdi = dst ∧
    Advances boundary (Common.Memory.memcpySteps c size) c t

end Hkdf.Proofs.NewExpand.Expand
