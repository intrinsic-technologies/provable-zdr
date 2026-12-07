import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Run
import P256.Proofs.Projective.Multiply.Machine.Basepoint.TableSteps.Copy

set_option autoImplicit false
namespace P256.Proofs.Projective.Multiply.Machine.Lookup.Scanning
open Program Field ProjectiveLookup P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Straight-line register blocks, including the flag-dependent digit comparisons. -/
def registerSpans : List (Nat × Nat × Nat) :=
  [(0x44ed,3,0x44f7), (0x44fc,6,0x450f), (0x4514,4,0x4522), (0x4527,4,0x453a), (0x453f,4,0x454d),
   (0x4550,3,0x455a), (0x455f,5,0x456e), (0x4573,4,0x4589), (0x458e,5,0x45a7), (0x45ac,3,0x45b7),
   (0x45ba,3,0x45c4), (0x45c9,5,0x45db), (0x45e0,4,0x45f6), (0x45fb,4,0x460f), (0x4614,3,0x461f),
   (0x4622,3,0x462c), (0x4631,5,0x4643), (0x4648,4,0x465e), (0x4663,4,0x4677), (0x467c,3,0x4687),
   (0x468a,3,0x4694), (0x4699,5,0x46ab), (0x46b0,4,0x46c6), (0x46cb,4,0x46df), (0x46e4,3,0x46ef),
   (0x46f2,3,0x46fc), (0x4701,5,0x4713), (0x4718,4,0x472e), (0x4733,4,0x4747), (0x474c,3,0x4757),
   (0x475a,3,0x4764), (0x4769,5,0x477b), (0x4780,4,0x4796), (0x479b,4,0x47af), (0x47b4,3,0x47bf),
   (0x47c2,3,0x47cc), (0x47d1,5,0x47e3), (0x47e8,4,0x47fe), (0x4803,5,0x481a), (0x481f,3,0x482a)]

def choiceSites : List Nat := [0x44f7, 0x455a, 0x45c4, 0x462c, 0x4694, 0x46fc, 0x4764, 0x47cc, 0x4837]
def selectSites : List Nat :=
  [0x450f, 0x4522, 0x453a,
   0x456e, 0x4589, 0x45a7,
   0x45db, 0x45f6, 0x460f,
   0x4643, 0x465e, 0x4677,
   0x46ab, 0x46c6, 0x46df,
   0x4713, 0x472e, 0x4747,
   0x477b, 0x4796, 0x47af,
   0x47e3, 0x47fe, 0x481a]
def copySites : List Nat := [0x454d, 0x45b7, 0x461f, 0x4687, 0x46ef, 0x4757, 0x47bf, 0x482a]

/-- Operations used by all eight scan rounds. The predicates are indexed by
the total instruction count from the entry to the lookup. -/
structure ScanSteps [Bindings] (s origin : RamState) (boundary : ReturnBoundary) (atRow : Nat → Nat → Prop) : Prop where
  registers : ∀ {tick off n stop}, (off,n,stop) ∈ registerSpans →
    atRow tick off → atRow (tick+n) stop
  choice : ∀ {tick off t}, off ∈ choiceSites → Advances boundary tick origin t → FrameState s t →
    (∃ c, Advances boundary 1 t c ∧ stackPtr c = stackPtr s-368 ∧
      stackTop c = Extracted.textAddress + BitVec.ofNat 64 off + 5 ∧
      P256.Proofs.SecretKeyFromBytes.ChoicePositions boundary c) →
    atRow tick off → atRow (tick+6) (off+5)
  copy : ∀ {tick off t}, off ∈ copySites → Advances boundary tick origin t →
    t.RIP = Extracted.textAddress + BitVec.ofNat 64 off →
    P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 12 →
    t.regValue .rsi = stackPtr s-248 → t.regValue .rdi = stackPtr s-344 →
    atRow tick off → atRow (tick+12) (off+3)
  select : ∀ {tick t}
    {x y : Nat} {select : Bool}
    (state : FrameState s t)
    (site : StackCallSite 0x114380 32 128)
    (member : site.codeOffset ∈ selectSites) (path : Advances boundary tick origin t)
    (atSite : atRow tick site.codeOffset) (rightOffset : Nat) (rightBound : rightOffset + 32 ≤ 768)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = s.regValue .rsi + BitVec.ofNat 64 rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt s (s.regValue .rsi + BitVec.ofNat 64 rightOffset) y)
    (choice : t.regValue .rcx = if select then 1 else 0),
    ∃ fuel u, Advances boundary fuel t u ∧ atRow (tick+fuel) (site.codeOffset+5) ∧ FrameState s u ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (if select then y else x) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 360 → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?)

theorem ScanSteps.untracked [Bindings] {s origin : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x1044a0 768 96 496) : ScanSteps s origin boundary (fun _ _ => True) where
  registers := by intros; trivial
  choice := by intros; trivial
  copy := by intros; trivial
  select := by
    intro tick t x y take frame site _ _ _ rightOffset rightBound rip left right dst hx hy choice
    obtain ⟨n,u,steps,rest⟩ := select_call pre frame site rightOffset rightBound rip left right dst hx hy choice
    exact ⟨n,u,steps,trivial,rest⟩

end P256.Proofs.Projective.Multiply.Machine.Lookup.Scanning
