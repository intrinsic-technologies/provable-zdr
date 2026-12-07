import P256.Proofs.Ecdh.PointAdd.Binary
set_option autoImplicit false
namespace P256.Proofs.Projective.Add.Call
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Program.FieldCall P256.Proofs.Field

def BinaryAfter [Bindings] {entry : BitVec 64} {reserve : Nat} (op : Nat → Nat → Nat) (s origin : RamState) (b : ReturnBoundary) (count : Nat)
    (site : Program.FieldCall.BinaryCallSite 920 632 entry reserve) (atReturn : Nat → RamState → Prop) : Prop :=
  ∀ {x y : Nat} (t : RamState), Advances b count origin t → FrameState s t 96 920 632 → ∀
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y),
    ∃ n u, Advances b n t u ∧ atReturn (count+n) u ∧ BinaryResult op s t u site x y

end P256.Proofs.Projective.Add.Call
