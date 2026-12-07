import P256.Proofs.Sec1.Affine.Uncompressed.Curve.FieldOperations
import P256.Proofs.Sec1.Affine.Uncompressed.Curve.Sites
import P256.Proofs.Sec1.Affine.Uncompressed.Interface
import P256.Proofs.Field.Add
import P256.Proofs.Field.Montgomery

set_option autoImplicit false

namespace P256.Proofs.Sec1.Affine.Uncompressed.Curve
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Field
open FieldCall ScalarFrame Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Straight-line instruction blocks in the uncompressed curve-equation check. -/
inductive Segment : BitVec 64 → Nat → BitVec 64 → Prop where
  | copyY : Segment 0x1109fa 8 0x110a2e
  | squareYArgs : Segment 0x110a2e 4 0x110a41
  | copyX : Segment 0x110a46 8 0x110a7a
  | squareXArgs : Segment 0x110a7a 4 0x110a8d
  | cubeXArgs : Segment 0x110a92 4 0x110aa3
  | storeA : Segment 0x110aa8 6 0x110ad8
  | linearArgs : Segment 0x110ad8 4 0x110aeb
  | addLinearArgs : Segment 0x110af0 4 0x110b01
  | storeB : Segment 0x110b06 8 0x110b42
  | addConstantArgs : Segment 0x110b42 4 0x110b55
  | outputX : Segment 0x110b5a 8 0x110b9a
  | outputY : Segment 0x110b9a 8 0x110bda
  | compareArgs : Segment 0x110bda 2 0x110be0

/-- The six measured field calls used to evaluate the curve equation. -/
inductive EquationCall : {entry : BitVec 64} → {reserve : Nat} →
    BinaryCallSite 3360 760 entry reserve → (Nat → Nat → Nat) → Prop where
  | squareY : EquationCall squareYSite multiplyMod
  | squareX : EquationCall squareXSite multiplyMod
  | cubeX : EquationCall cubeXSite multiplyMod
  | linearX : EquationCall linearXSite multiplyMod
  | addLinear : EquationCall addLinearSite addMod
  | addConstant : EquationCall addConstantSite addMod


/-- Carry the caller's physical prefix along the raw proof. A nested field call
chooses its own successor, so the representation and prefix refer to the same state. -/
structure EquationWalk [Bindings] (s : RamState) (boundary : ReturnBoundary) (track : Nat → RamState → Prop) : Prop where
  block {k n : Nat} {pc stop : BitVec 64} {t u : RamState} : Segment pc n stop → track k t → Frame s t →
    t.RIP = pc → Advances boundary n t u → u.RIP = stop → track (k+n) u
  field {k : Nat} {t : RamState} {entry : BitVec 64} {reserve x y : Nat} {op : Nat → Nat → Nat}
      (site : BinaryCallSite 3360 760 entry reserve) : EquationCall site op → track k t → Frame s t →
    ∀ (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y),
    ∃ fuel u, track (k+fuel) u ∧ Advances boundary fuel t u ∧ Frame s u ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (op x y) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 760 → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 3360]

theorem EquationWalk.raw [Bindings] {s : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (pre : AffineDecodePre s boundary bytes) : EquationWalk s boundary (fun _ _ => True) := by
  constructor
  · intros; trivial
  · intro k t entry reserve x y op site selected _ st ip input right output hx hy
    have routine : ∀ v, BinaryFieldPre v boundary entry reserve →
        MontgomeryAt v (v.regValue .rsi) x → MontgomeryAt v (v.regValue .rdx) y →
        ∃ u, CalleeResult v u boundary 32 reserve ∧ MontgomeryAt u (v.regValue .rdi) (op x y) := by
      cases selected <;> first | exact fun _ hp a b => field_mul_correct hp a b | exact fun _ hp a b => field_add_correct hp a b
    obtain ⟨n,u,ran,post⟩ := binary_call pre.toCalleePre st site routine ip input right output hx hy
    exact ⟨n,u,trivial,ran,post⟩

end P256.Proofs.Sec1.Affine.Uncompressed.Curve
