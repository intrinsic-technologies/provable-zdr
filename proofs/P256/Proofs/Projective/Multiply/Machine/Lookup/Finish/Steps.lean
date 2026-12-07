import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Steps
import P256.Proofs.Projective.Multiply.Machine.Lookup.Finish.State
import P256.Proofs.Projective.Multiply.Machine.Lookup.Negate.Correct

set_option autoImplicit false
namespace P256.Proofs.Projective.Multiply.Machine.Lookup.Finishing
open Program Field ProjectiveLookup P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Scanning

def signSpans : List (Nat × Nat × Nat) :=
  [(0x482d,3,0x4837),(0x483c,1,0x483e),(0x483e,8,0x486c),(0x486c,3,0x487c),
   (0x4881,1,0x4889),(0x4889,8,0x48bd),(0x48bd,8,0x48f1),(0x48f1,6,0x490a),
   (0x490f,4,0x4921),(0x4926,4,0x4938),(0x493d,3,0x4948),(0x494b,3,0x495b)]
def signSelectSites : List Nat := [0x490a,0x4921,0x4938]

structure SignSteps [Bindings] (s origin : RamState) (boundary : ReturnBoundary) (atRow : Nat → Nat → Prop) : Prop
    extends ScanSteps s origin boundary atRow where
  frame : ∀ {tick off count stop t}, (off,count,stop) ∈ signSpans →
    Advances boundary tick origin t → FrameState s t → atRow tick off → atRow (tick+count) stop
  negate : ∀ {tick t c x}, Advances boundary tick origin t → FrameState s t → atRow tick 0x487c →
    Advances boundary 1 t c → (returnBoundary c).rip = 0x104881 → stackPtr c = stackPtr s-368 →
    c.regValue .rsi = stackPtr s-248 → c.regValue .rdi = stackPtr s-112 →
    CalleePre c boundary 0x1137d0 32 32 24 → MontgomeryAt c (c.regValue .rsi) x →
    ∃ n u, Advances boundary n c u ∧ CalleeResult c u boundary 32 24 ∧
      MontgomeryAt u (c.regValue .rdi) ((Operations.domain.p-x)%Operations.domain.p) ∧ atRow (tick+(1+n)) 0x4881
  selectStack : ∀ {tick t}
    {x y : Nat} {select : Bool}
    (state : FrameState s t)
    (site : BinaryCallSite 0x114380 128)
    (member : site.codeOffset ∈ signSelectSites) (path : Advances boundary tick origin t)
    (atSite : atRow tick site.codeOffset) (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y)
    (choice : t.regValue .rcx = if select then 1 else 0),
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (tick+fuel) (site.codeOffset+5) ∧ FrameState s u ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (if select then y else x) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 360 → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?)
  copyBack : ∀ {tick t}, Advances boundary tick origin t → t.RIP = 0x104948 →
    P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 12 →
    t.regValue .rsi = stackPtr s-248 → t.regValue .rdi = stackPtr s-344 →
    atRow tick 0x4948 → atRow (tick+12) 0x494b
  output : ∀ {tick t}, Advances boundary tick origin t → t.RIP = 0x10495b →
    P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 12 →
    t.regValue .rsi = stackPtr s-344 → t.regValue .rdi = s.regValue .rdi →
    atRow tick 0x495b → atRow (tick+12) 0x495e

theorem SignSteps.untracked [Bindings] {s origin : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x1044a0 768 96 496) : SignSteps s origin boundary (fun _ _ => True) where
  toScanSteps := ScanSteps.untracked pre
  frame := by intros; trivial
  copyBack := by intros; trivial
  output := by intros; trivial
  negate := by
    intro tick t c x _ _ _ _ _ _ _ _ cp hx
    obtain ⟨u,result,value⟩ := Negate.negate_correct cp hx
    obtain ⟨n,run⟩ := result.execution
    exact ⟨n,u,run,result,value,trivial⟩
  selectStack := by
    intro tick t x y take frame site _ _ _ rip left right dst hx hy choice
    obtain ⟨n,u,run,rest⟩ := select_stack pre frame site rip left right dst hx hy choice
    exact ⟨n,u,run,trivial,rest⟩

end P256.Proofs.Projective.Multiply.Machine.Lookup.Finishing
