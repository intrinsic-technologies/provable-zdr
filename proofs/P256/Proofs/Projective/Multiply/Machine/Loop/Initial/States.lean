import P256.Proofs.Projective.Multiply.Machine.Loop.Round.State
import P256.Proofs.Projective.Multiply.Machine.Lookup.Interface

set_option autoImplicit false
namespace P256.Proofs.Projective.Multiply.Machine.Loop.Initial
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Program.ScalarFrame

abbrev AfterLookup [Bindings] (s t : RamState) (boundary : ReturnBoundary) (table : Fin 8 → Projective) : Prop :=
  FrameState s t 96 1400 376 ∧
    t.RIP = 0x1032e4 ∧ ProjectiveAt t (stackPtr s - 336) Projective.identity ∧
    ProjectiveAt t (stackPtr s - 144) Projective.identity ∧
    ProjectiveAt t (stackPtr s - 240)
      (ProjectiveLookup.signedLookup table (memLoad s.external (s.regValue .rcx + 64) 8)) ∧
    t.regValue .rbx = s.regValue .rsi ∧ t.regValue .rbp = s.regValue .rcx ∧
    t.regValue .r12 = stackPtr s - 240 ∧ t.regValue .r13 = 0 ∧
    t.regValue .r14 = stackPtr s - 144 ∧ t.regValue .r15 = s.regValue .rsi ∧
    memLoad t.external (stackPtr s - 376) 64 = 65 ∧
    memLoad t.external (stackPtr s - 360) 64 = s.regValue .rdi

abbrev AfterAdd [Bindings] (s t : RamState) (boundary : ReturnBoundary) (table : Fin 8 → Projective) : Prop :=
  FrameState s t 96 1400 376 ∧
    t.RIP = 0x1032ef ∧ ProjectiveAt t (stackPtr s - (336 : BitVec 64)) Projective.identity ∧
    ProjectiveAt t (stackPtr s - (144 : BitVec 64)) (Projective.identity.add
      (ProjectiveLookup.signedLookup table (memLoad s.external (s.regValue .rcx + 64) 8))) ∧
    t.regValue .rbx = s.regValue .rsi ∧ t.regValue .rbp = s.regValue .rcx ∧
    t.regValue .r12 = stackPtr s - (240 : BitVec 64) ∧ t.regValue .r13 = 0 ∧
    t.regValue .r14 = stackPtr s - (144 : BitVec 64) ∧ t.regValue .r15 = s.regValue .rsi ∧
    memLoad t.external (stackPtr s - (376 : BitVec 64)) 64 = 65 ∧
    memLoad t.external (stackPtr s - (360 : BitVec 64)) 64 = s.regValue .rdi

abbrev AfterCopy [Bindings] (s t : RamState) (boundary : ReturnBoundary) (table : Fin 8 → Projective) : Prop :=
  FrameState s t 96 1400 376 ∧
    t.RIP = 0x103302 ∧
    ProjectiveAt t (stackPtr s - 336) (ProjectiveLoop.accumulator table (Round.digits s) 0) ∧
    t.regValue .rbx = s.regValue .rsi ∧ t.regValue .r9 = s.regValue .rcx ∧
    t.regValue .r13 = 0 ∧
    memLoad t.external (stackPtr s - 376) 64 = 65 ∧
    memLoad t.external (stackPtr s - 360) 64 = s.regValue .rdi

end P256.Proofs.Projective.Multiply.Machine.Loop.Initial
