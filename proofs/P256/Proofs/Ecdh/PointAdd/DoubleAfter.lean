import P256.Proofs.Ecdh.PointAdd.Unary

set_option autoImplicit false
namespace P256.Proofs.Projective.Add.Call
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Program.FieldCall P256.Proofs.Field

abbrev DoubleResult [Bindings] (s t u : RamState) (site : UnaryCallSite 0x1137f0 16) (x : Nat) : Prop :=
    FrameState s u 96 920 632 ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) ((x+x)%P256.Spec.Operations.domain.p) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 632 → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 920]

def DoubleAfter [Bindings] (s origin : RamState) (b : ReturnBoundary) (count : Nat)
    (site : UnaryCallSite 0x1137f0 16) (atReturn : Nat → RamState → Prop) : Prop :=
  ∀ {x : Nat} (t : RamState), Advances b count origin t → FrameState s t 96 920 632 → ∀
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x),
    ∃ n u, Advances b n t u ∧ atReturn (count+n) u ∧ DoubleResult s t u site x

end P256.Proofs.Projective.Add.Call
