import P256.Proofs.PublicKeyWrapper.Memory
import P256.Proofs.Common.Instructions.CrossPageStore

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program
open P256.Proofs.Common.Instructions

theorem stack_within [Bindings] {initial s : RamState} (stack : Stack.Valid initial 3832)
    (state : State initial s 344) {off len : Nat} (h : off+len+48 ≤ 344)
    {a : BitVec 64} (ha : (Component.mem (stackPtr s + BitVec.ofNat 64 off) len).Covers a) :
    (workRegion initial).Contains a.toNat := by
  rw [ScalarFrame.scalar_stack_address state.rsp (by decide) (by omega)] at ha
  exact work_contains stack (by omega) (by omega) ha

end P256.Proofs.PublicKeyWrapper.Compute.Tag
