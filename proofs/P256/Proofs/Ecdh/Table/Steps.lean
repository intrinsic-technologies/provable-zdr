import P256.Proofs.Ecdh.Table.Sites
import P256.Proofs.Ecdh.Table.Support

set_option autoImplicit false
namespace P256.Proofs.Ecdh.Table
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame
open Projective.Multiply.Machine.Loop

/-- Transport an invariant at each register block, twelve-word copy and point addition in the table construction. -/
structure Steps [Bindings] (s : RamState) (boundary : ReturnBoundary) (atStep : Nat → RamState → Prop) : Prop where
  registers : ∀ {j t u first last count}, atStep j t → (first,last,count) ∈ registerBlocks →
    t.RIP = Extracted.textAddress + BitVec.ofNat 64 first →
    Advances boundary count t u → u.RIP = Extracted.textAddress + BitVec.ofNat 64 last →
    atStep (j+count) u
  copy : ∀ {j t u offset destination source}, atStep j t → offset ∈ copySites → Ecdh.Frame s t →
    t.RIP = Extracted.textAddress + BitVec.ofNat 64 offset →
    destination ≤ 2056 → 144 ≤ destination → source ≤ 2056 → 96 ≤ source+8 →
    (destination+96 ≤ source ∨ source+96 ≤ destination) →
    t.regValue .rdi = stackPtr s-BitVec.ofNat 64 destination → t.regValue .rcx = 12 →
    t.regValue .rsi = stackPtr s-BitVec.ofNat 64 source →
    Advances boundary 12 t u → u.RIP = Extracted.textAddress + BitVec.ofNat 64 offset + (3 : BitVec 64) → atStep (j+12) u
  add : ∀ {j t left right outputOffset sourceOffset}, atStep j t → ∀
    (state : FrameState s t 32 3464 2056) (site : CallSite 0x1051f0) (known : site.offset ∈ addSites)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.offset)
    (outputBound : outputOffset ≤ 2056) (outputSaved : 144 ≤ outputOffset)
    (sourceBound : sourceOffset ≤ 2056) (sourceLength : 96 ≤ sourceOffset + 8)
    (apart : outputOffset + 96 ≤ sourceOffset ∨ sourceOffset + 96 ≤ outputOffset)
    (dst : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 outputOffset)
    (src : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 sourceOffset)
    (leftAt : ProjectiveAt t (stackPtr s - BitVec.ofNat 64 outputOffset) left)
    (rightAt : ProjectiveAt t (stackPtr s - BitVec.ofNat 64 sourceOffset) right),
    ∃ n u, Advances boundary n t u ∧ PointCallResult s t u boundary site.returnRip outputOffset (left.add right) ∧
      atStep (j+n) u

theorem untracked [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x100000 32 32 3464) : Steps s boundary (fun _ _ => True) := by
  constructor
  · intros
    trivial
  · intros
    trivial
  · intro j t left right dstOff srcOff _ frame site _ rip hd hs hr hl apart dst src lhs rhs
    obtain ⟨u,result⟩ := add_call pre frame site rip hd hs hr hl apart dst src lhs rhs
    obtain ⟨n,run⟩ := result.execution
    exact ⟨n,u,run,result,trivial⟩

end P256.Proofs.Ecdh.Table
