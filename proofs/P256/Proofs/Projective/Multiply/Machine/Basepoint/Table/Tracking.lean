import P256.Proofs.Projective.Multiply.Machine.Basepoint.TableSteps.Add
import P256.Proofs.Projective.Multiply.Machine.Basepoint.TableSteps.Copy

set_option autoImplicit false

namespace P256.Proofs.Projective.Multiply.Machine.Basepoint.Table
open Prelude X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame TableSteps
open P256.Spec.Program

/-- Straight-line register setup blocks in the public basepoint table construction. -/
inductive BasepointRegisterBlock where
  | at10e701
  | at10e71e
  | at10e750
  | at10e75f
  | at10e76d
  | at10e787
  | at10e792
  | at10e7a0
  | at10e7ae
  | at10e7c8
  | at10e7d3
  | at10e7e1
  | at10e7ef
  | at10e809
  | at10e814
  | at10e822
  | at10e835
  | at10e84f
  | at10e85a
  | at10e868
  | at10e87b
  | at10e895
  | at10e8a0
  | at10e8ae
  | at10e8c1
  | at10e8db
  | at10e8e6
  | at10e8f4

namespace BasepointRegisterBlock

def span : BasepointRegisterBlock → BitVec 64 × BitVec 64 × Nat
  | .at10e701 => (0x10e701, 0x10e71b, 5)
  | .at10e71e => (0x10e71e, 0x10e74d, 7)
  | .at10e750 => (0x10e750, 0x10e75a, 2)
  | .at10e75f => (0x10e75f, 0x10e76a, 3)
  | .at10e76d => (0x10e76d, 0x10e784, 4)
  | .at10e787 => (0x10e787, 0x10e78d, 2)
  | .at10e792 => (0x10e792, 0x10e79d, 3)
  | .at10e7a0 => (0x10e7a0, 0x10e7ab, 3)
  | .at10e7ae => (0x10e7ae, 0x10e7c5, 4)
  | .at10e7c8 => (0x10e7c8, 0x10e7ce, 2)
  | .at10e7d3 => (0x10e7d3, 0x10e7de, 3)
  | .at10e7e1 => (0x10e7e1, 0x10e7ec, 3)
  | .at10e7ef => (0x10e7ef, 0x10e806, 4)
  | .at10e809 => (0x10e809, 0x10e80f, 2)
  | .at10e814 => (0x10e814, 0x10e81f, 3)
  | .at10e822 => (0x10e822, 0x10e832, 3)
  | .at10e835 => (0x10e835, 0x10e84c, 4)
  | .at10e84f => (0x10e84f, 0x10e855, 2)
  | .at10e85a => (0x10e85a, 0x10e865, 3)
  | .at10e868 => (0x10e868, 0x10e878, 3)
  | .at10e87b => (0x10e87b, 0x10e892, 4)
  | .at10e895 => (0x10e895, 0x10e89b, 2)
  | .at10e8a0 => (0x10e8a0, 0x10e8ab, 3)
  | .at10e8ae => (0x10e8ae, 0x10e8be, 3)
  | .at10e8c1 => (0x10e8c1, 0x10e8d8, 4)
  | .at10e8db => (0x10e8db, 0x10e8e1, 2)
  | .at10e8e6 => (0x10e8e6, 0x10e8f1, 3)
  | .at10e8f4 => (0x10e8f4, 0x10e904, 3)

end BasepointRegisterBlock

def tableCopyOffsets : List Nat :=
  [0xe71b, 0xe74d, 0xe76a, 0xe784, 0xe79d, 0xe7ab, 0xe7c5,
   0xe7de, 0xe7ec, 0xe806, 0xe81f, 0xe832, 0xe84c, 0xe865,
   0xe878, 0xe892, 0xe8ab, 0xe8be, 0xe8d8, 0xe8f1, 0xe904]

def publicAdditionSites : List (Loop.CallSite 0x1051f0) :=
  [add1164ca, add1164fd, add11653e, add11657f, add1165c5, add11660b, add116651]

inductive PointCopySource (s t : RamState) : Prop where
  | generator (addr : t.regValue .rsi = 0x202ac8)
  | stack (offset : Nat) (below : offset ≤ 3352) (above : 96 ≤ offset + 8)
      (addr : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 offset)

/-- Carry a caller's state predicate through the straight-line register blocks,
REP copies and nested additions that construct the eight basepoint multiples. -/
structure Tracking [Bindings] (s : RamState) (boundary : ReturnBoundary) (atState : Nat → RamState → Prop) : Prop where
  registers : ∀ (block : BasepointRegisterBlock) {tick t u}, atState tick t →
    t.RIP = block.span.1 → Advances boundary block.span.2.2 t u → u.RIP = block.span.2.1 →
    atState (tick + block.span.2.2) u
  copy : ∀ {tick : Nat} {t u : RamState} {off dest : Nat}, atState tick t → off ∈ tableCopyOffsets → off + 3 < 118431 →
    t.RIP = Extracted.textAddress + BitVec.ofNat 64 off →
    P256.Proofs.Common.Instructions.RepMovsqAny.ReadyRepLoop 0x48 t 12 →
    PointCopySource s t → t.regValue .rdi = stackPtr s - BitVec.ofNat 64 dest →
    dest ≤ 3352 → 96 ≤ dest+8 → Advances boundary 12 t u →
    u.RIP = Extracted.textAddress + BitVec.ofNat 64 off + (3 : BitVec 64) → atState (tick+12) u
  addition : ∀ {tick t c site offset source left right}, atState tick t →
    site ∈ publicAdditionSites → t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.offset →
    CalleePre s boundary 0x10e6f0 32 65 3352 → FrameState s t 65 3352 1944 →
    AddEntered s t c boundary site offset source left right → 144 ≤ offset → offset ≤ 1944 →
    (source = 0x202ac8 ∨ source = stackPtr s - 144) →
    ∃ n u, Advances boundary n t u ∧ PointCallResult s t u boundary site.returnRip offset (left.add right) ∧
      atState (tick+n) u

theorem Tracking.raw [Bindings] {s : RamState} {b : ReturnBoundary} :
    Tracking s b (fun _ _ => True) where
  registers := by intros; trivial
  copy := by intros; trivial
  addition := by
    intro tick t c site offset source left right _ _ _ pre state entry lower upper _
    obtain ⟨u,post,value⟩ := projective_add_correct entry.valid entry.leftAt entry.rightAt
    obtain ⟨n,run⟩ := post.execution
    exact ⟨1+n,u,entry.step.trans run,finish_call pre state entry.step entry.ready entry.effect
      entry.dst upper lower (by decide) post value,trivial⟩

end P256.Proofs.Projective.Multiply.Machine.Basepoint.Table
