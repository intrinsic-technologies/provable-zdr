import P256.Proofs.Program.FieldCall.Binary
import P256.Proofs.Program.FieldCall.Unary
import P256.Proofs.Field.Add
import P256.Proofs.Field.Subtract
import P256.Proofs.Field.Montgomery
import P256.Proofs.Field.Double

set_option autoImplicit false
namespace P256.Proofs.Projective.Double
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.FieldCall P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def bodySpans : List (Nat × Nat × Nat) :=
  [(0x105dc3,20,0x105e1c), (0x105e21,3,0x105e2f), (0x105e34,20,0x105e8d), (0x105e92,2,0x105e9d), (0x105ea2,20,0x105f24),
   (0x105f29,12,0x105f70), (0x105f75,3,0x105f80), (0x105f85,12,0x105fcc), (0x105fd1,20,0x10604e), (0x106053,12,0x10609a),
   (0x10609f,12,0x1060e6), (0x1060eb,3,0x1060f9), (0x1060fe,3,0x10610e), (0x106113,12,0x10615a), (0x10615f,11,0x1061a9),
   (0x1061ae,20,0x10621f), (0x106224,4,0x106235), (0x10623a,3,0x106245), (0x10624a,12,0x106291), (0x106296,3,0x1062a3),
   (0x1062a8,12,0x1062e3), (0x1062e8,4,0x1062f9), (0x1062fe,12,0x106342), (0x106347,3,0x106355), (0x10635a,20,0x1063b4),
   (0x1063b9,3,0x1063c7), (0x1063cc,12,0x106410), (0x106415,3,0x106428), (0x10642d,4,0x106440), (0x106445,3,0x106450),
   (0x106455,2,0x10645d), (0x106462,24,0x1064e5)]

def pointSpans : List Nat := [0x105dc3, 0x105e34, 0x10635a, 0x106462]

def binarySites : List (Nat × Nat) :=
  [(0x5e1c,0x113890), (0x5e8d,0x113890), (0x5f24,0x113890), (0x5f70,0x1137e0), (0x5fcc,0x1137c0),
   (0x604e,0x1137e0), (0x609a,0x1137c0), (0x60e6,0x113890), (0x60f9,0x113890), (0x615a,0x1137c0),
   (0x61a9,0x113890), (0x621f,0x1137c0), (0x6235,0x1137e0), (0x6291,0x1137c0), (0x62e3,0x1137c0),
   (0x62f9,0x1137e0), (0x6342,0x113890), (0x6355,0x1137c0), (0x63b4,0x113890), (0x6410,0x113890),
   (0x6428,0x1137e0), (0x6440,0x113890)]

def doublingSites : List Nat :=
  [0x5e2f, 0x5e9d, 0x5f80, 0x610e, 0x6245,
   0x62a3, 0x63c7, 0x6450, 0x645d]

inductive FieldOperation : BitVec 64 → Nat → (Nat → Nat → Nat) → Prop where
  | multiply : FieldOperation 0x113890 280 (fun x y => x*y%Operations.domain.p)
  | add : FieldOperation 0x1137c0 16 (fun x y => (x+y)%Operations.domain.p)
  | subtract : FieldOperation 0x1137e0 24 (Standards.SECG.ECC.Curve.fieldSub Operations.domain.p)

structure BodySteps [Bindings] (s origin : RamState) (boundary : ReturnBoundary) (atRow : Nat → BitVec 64 → Prop) : Prop where
  regular : ∀ {tick off n stop t}, (off,n,stop) ∈ bodySpans →
    Advances boundary tick origin t → FrameState s t 96 1016 728 →
    (off ∈ pointSpans → t.regValue .rbx = s.regValue .rdi) → atRow tick (BitVec.ofNat 64 off) →
    atRow (tick+n) (BitVec.ofNat 64 stop)
  binary : ∀ {tick entry reserve op x y t}, FieldOperation entry reserve op →
    (site : BinaryCallSite 1016 728 entry reserve) → (site.codeOffset,entry.toNat) ∈ binarySites →
    Advances boundary tick origin t → FrameState s t 96 1016 728 →
    atRow tick (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) →
    BinaryContinuation s t boundary site x y op
      (fun n _ => atRow (tick+n) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5))
  double : ∀ {tick off x t}, (layout : StackCallLayout 1016 32 32 16) → off ∈ doublingSites →
    Advances boundary tick origin t → FrameState s t 96 1016 728 →
    atRow tick (Extracted.textAddress+BitVec.ofNat 64 off) →
    ∀ v, Advances boundary 1 t v →
      (callEffect (fun _ => 0x1137f0) (Extracted.textAddress+BitVec.ofNat 64 off+5) t).Holds t v →
      stackPtr v = stackPtr s-736 → v.regValue .rsi = stackPtr s-BitVec.ofNat 64 layout.inputOffset →
      v.regValue .rdi = stackPtr s-BitVec.ofNat 64 layout.outputOffset →
      CalleePre v boundary 0x1137f0 32 32 16 → MontgomeryAt v (v.regValue .rsi) x →
      ∃ n u, Advances boundary n v u ∧ CalleeResult v u boundary 32 16 ∧
        MontgomeryAt u (v.regValue .rdi) ((x+x)%Operations.domain.p) ∧
        atRow (tick+(1+n)) (Extracted.textAddress+BitVec.ofNat 64 off+5)

theorem BodySteps.untracked [Bindings] {s origin : RamState} {boundary : ReturnBoundary} :
    BodySteps s origin boundary (fun _ _ => True) where
  regular := by intros; trivial
  binary := by
    intro tick entry reserve op x y t operation site _ _ _ _ v one sp ret si dx di _ cp lhs rhs
    have solved : ∃ u, CalleeResult v u boundary 32 reserve ∧ MontgomeryAt u (v.regValue .rdi) (op x y) := by
      cases operation with
      | multiply => exact field_mul_correct cp lhs rhs
      | add => exact field_add_correct cp lhs rhs
      | subtract =>
        obtain ⟨u,result,value⟩ := field_subtract_correct cp lhs rhs
        exact ⟨u,result,by simpa only [Standards.SECG.ECC.Curve.fieldSub,Nat.mod_eq_of_lt lhs.1,Nat.mod_eq_of_lt rhs.1] using value⟩
    obtain ⟨u,result,value⟩ := solved
    obtain ⟨n,run⟩ := result.execution
    exact ⟨n,u,run,result,value,trivial⟩
  double := by
    intro tick off x t layout _ _ _ _ v _ _ _ _ _ cp value
    obtain ⟨u,result,field⟩ := field_double_correct cp value
    obtain ⟨n,run⟩ := result.execution
    exact ⟨n,u,run,result,field,trivial⟩

end P256.Proofs.Projective.Double
