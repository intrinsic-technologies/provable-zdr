import P256.Proofs.Sec1.Affine.Uncompressed.Interface

set_option autoImplicit false

namespace P256.Proofs.Sec1.Affine.Uncompressed.Parse
open P256.Spec P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Stack operands and control word at the final constant-time field selection. -/
structure FieldSelectionArgs (y : Bool) (s a : RamState) (x : Nat) : Prop where
  left : a.regValue .rsi = stackPtr s - BitVec.ofNat 64 (if y then 152 else 512)
  right : a.regValue .rdx = stackPtr s - BitVec.ofNat 64 (if y then 664 else 592)
  dest : a.regValue .rdi = stackPtr s - BitVec.ofNat 64 (if y then 312 else 280)
  choice : a.regValue .rcx = if decide (x < Operations.domain.p) then 1 else 0
  zero : MontgomeryAt a (stackPtr s - BitVec.ofNat 64 (if y then 152 else 512)) 0
  value : MontgomeryAt a (stackPtr s - BitVec.ofNat 64 (if y then 664 else 592)) (canonical x)

/-- The Y selection saves its validity byte. The later X selection preserves it
and the already parsed Y coordinate. -/
abbrev FinishedAt (y : Bool) (s t u : RamState) (x : Nat) : Prop :=
  MontgomeryAt u (stackPtr s - BitVec.ofNat 64 (if y then 312 else 280)) (canonical x) ∧
  (if y then u.regValue .r14 else u.regValue .r13) = stackPtr s - BitVec.ofNat 64 (if y then 312 else 280) ∧
  (∀ r ∈ (if y then [Syntax.Reg.rbx,.rbp,.r12,.r13,.r15] else [.rbx,.rbp,.r12,.r14,.r15]),
    u.regValue r = t.regValue r) ∧
  (if y then u.external[stackPtr s-748]? = some (if x < Operations.domain.p then 1 else 0) else
    ∀ off len : Nat, (off,len) ∈ [(312,32),(748,1)] → ∀ i < len,
      u.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]? =
        t.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]?)

/-- Given the concrete callee's value, saved registers and stack frame, recover
the calling parser's representation at that return. -/
abbrev AfterFieldSelection (y : Bool) (s t a : RamState) (x : Nat) : Prop :=
  let out := if y then 312 else 280
  ∀ u, MontgomeryAt u (stackPtr s-BitVec.ofNat 64 out) (if decide (x < Operations.domain.p) then canonical x else 0) →
    (∀ r ∈ [Syntax.Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.regValue r = a.regValue r) →
    (∀ off len : Nat, off ≤ 760 → len ≤ off+8 → (off+32 ≤ out ∨ out+len ≤ off) → ∀ i < len,
      u.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]? =
        a.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]?) →
    FinishedAt y s t u x

end P256.Proofs.Sec1.Affine.Uncompressed.Parse
