import P256.Proofs.Ecdh.PointAdd.After
import P256.Proofs.Ecdh.PointAdd.DoubleAfter

set_option autoImplicit false
namespace P256.Proofs.Projective.Add.Call
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- A callback for a concrete point-add segment. The count starts at the beginning
of this stage; the callback receives the raw prefix reaching that segment. -/
abbrev BinarySegment [Bindings] {entry : BitVec 64} {reserve : Nat} (op : Nat → Nat → Nat)
    (s stage : RamState) (b : ReturnBoundary) (atPC : Nat → BitVec 64 → Prop)
    (pc : BitVec 64) (length : Nat) (site : BinaryCallSite entry reserve) :=
  ∀ {n t}, Advances b n stage t → FrameState s t 96 920 632 →
    t.regValue .rbx = s.regValue .rdi →
    (pc.toNat ≤ 0x105680 → t.regValue .r14 = s.regValue .rsi) →
    atPC n pc → BinaryAfter op s t b length site
      (fun k _ => atPC (n+k) (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + 5))

abbrev DoubleSegment [Bindings] (s stage : RamState) (b : ReturnBoundary)
    (atPC : Nat → BitVec 64 → Prop) (pc : BitVec 64) (length : Nat) (site : UnaryCallSite 0x1137f0 16) :=
  ∀ {n t}, Advances b n stage t → FrameState s t 96 920 632 →
    t.regValue .rbx = s.regValue .rdi →
    (pc.toNat ≤ 0x105680 → t.regValue .r14 = s.regValue .rsi) →
    atPC n pc → DoubleAfter s t b length site
      (fun k _ => atPC (n+k) (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + 5))

end P256.Proofs.Projective.Add.Call
