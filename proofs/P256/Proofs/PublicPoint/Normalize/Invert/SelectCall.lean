import P256.Proofs.Program.FieldCall.Binary

set_option autoImplicit false

namespace P256.Proofs.PublicPoint.Normalize

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open P256.Proofs.Program P256.Proofs.Program.FieldCall P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open X86 X86.Machine X86.UserProcess X86Proofs

variable {outerEntry : BitVec 64} {outerInput outerOutput outerReserve frameOffset : Nat}

variable {inputRegister : Syntax.Reg}

theorem select_binary_call [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {entry : BitVec 64} {reserve x y : Nat} {op : Nat → Nat → Nat}
    (pre : CalleePre s boundary outerEntry outerInput outerOutput outerReserve inputRegister) (state : FrameState s t outerOutput outerReserve (BitVec.ofNat 64 frameOffset))
    (site : BinaryCallSite outerReserve frameOffset entry reserve)
    (routine : ∀ (v : RamState), BinaryFieldPre v boundary entry reserve → v.regValue .rcx = t.regValue .rcx →
      MontgomeryAt v (v.regValue .rsi) x → MontgomeryAt v (v.regValue .rdx) y →
      ∃ u, CalleeResult v u boundary 32 reserve ∧ MontgomeryAt u (v.regValue .rdi) (op x y))
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y) :
    ∃ fuel u, Advances boundary fuel t u ∧ FrameState s u outerOutput outerReserve (BitVec.ofNat 64 frameOffset) ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (op x y) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ frameOffset → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s outerReserve] := by
  obtain ⟨fuel,u,steps,_,post⟩ := binary_call_tracked (atStep := fun _ _ => True) pre state site
    (fun v _ _ _ _ _ _ rcx valid left right => by
      obtain ⟨u,result,value⟩ := routine v valid rcx left right
      obtain ⟨count,steps⟩ := result.execution
      exact ⟨count,u,steps,result,value,trivial⟩) rip input right output hx hy
  exact ⟨fuel,u,steps,post⟩

end P256.Proofs.PublicPoint.Normalize
