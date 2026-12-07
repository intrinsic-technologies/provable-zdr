import P256.Proofs.Ecdh.Initial.Support

set_option autoImplicit false
namespace P256.Proofs.Ecdh.Normalize
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame FieldCall Field Ecdh.Initial

/-- Execute the field selector after the measured setup from the given starting state. -/
def SelectAfter [Bindings] (s t : RamState) (boundary : ReturnBoundary) (count : Nat)
    (site : BinaryCallSite 3464 2056 0x114380 128) (atReturn : Nat → RamState → Prop) : Prop :=
  ∀ {x y : Nat} {select : Bool} (v : RamState), Advances boundary count t v → Ecdh.Frame s v → ∀
    (rip : v.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : v.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : v.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : v.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt v (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt v (stackPtr s - BitVec.ofNat 64 site.rightOffset) y)
    (choice : (v.regValue .rcx).setWidth 8 = if select then 1 else 0),
    ∃ n u, Advances boundary n v u ∧ SelectResult s v u boundary
      (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) site.layout.outputOffset (if select then y else x) ∧
      atReturn (count+n) u

theorem selectAfterRaw [Bindings] {s t : RamState} {boundary : ReturnBoundary} {count : Nat}
    {site : BinaryCallSite 3464 2056 0x114380 128} (pre : CalleePre s boundary 0x100000 32 32 3464) :
    SelectAfter s t boundary count site (fun _ _ => True) := by
  intro x y select v _ frame rip input right output hx hy choice
  obtain ⟨fuel,u,run,frame,rip,value,saved,bytes,_⟩ := PublicPoint.Normalize.select_binary_call
    (op := fun x y => if select then y else x) pre frame site
    (fun v hp hc hx hy => Projective.Multiply.Machine.Lookup.Select.field_select_low8_correct hp hx hy
      ((congrArg (fun w : BitVec 64 => w.setWidth 8) hc).trans choice))
    rip input right output hx hy
  exact ⟨fuel,u,run,⟨frame,⟨fuel,run⟩,rip,value,saved,bytes⟩,trivial⟩

end P256.Proofs.Ecdh.Normalize
