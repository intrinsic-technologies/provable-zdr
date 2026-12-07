import P256.Proofs.PublicKeyWrapper.State
import P256.Proofs.Program.CalleeStack
import P256.Proofs.PublicPoint.Correct
import P256.Proofs.Sec1Serialize
import P256.Proofs.Sec1.Representation

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

theorem push_bytes {initial s t : RamState}
    (stack : Stack.Valid initial 3832)
    (agrees : AgreesExcept [.reg 4, .mem (stackPtr initial - 352) 8, .rip] s t)
    {offset len : Nat} (above : offset ≤ 344) (below : len ≤ offset+8)
    (i : Nat) (hi : i < len) :
    t.external[stackPtr initial - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
      s.external[stackPtr initial - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? := by
  apply agrees.byte
  intro c member covered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact covered.elim
  · obtain ⟨j, hj, eq⟩ := covered
    exact stack_sub_apart stack (a := 352) (b := offset) (na := 8) (nb := len)
      (by decide) (by omega) (by decide) below (.inl (by omega)) j hj i hi eq.symm
  · exact covered.elim

def pointLayout : StackCallLayout 3832 32 65 3352 :=
  ⟨352, 344, 120, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

theorem point_entry [bindings : Bindings]
    {initial s : RamState} {input : ByteArray} {slices : Array Input} {d : Nat}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x101fac) (src : s.regValue .rsi = stackPtr initial - 344)
    (dst : s.regValue .rdi = stackPtr initial - 120)
    (saved : s.regValue .r15 = stackPtr initial - 120)
    (scalar : SecretKeyFromBytes.Scalar.Nat256At s (stackPtr initial - 344) d) :
    ∃ v, Advances (returnBoundary initial) 1 s v ∧ State initial v 352 ∧
      v.regValue .rsi = stackPtr initial-344 ∧ v.regValue .rdi = stackPtr initial-120 ∧
      v.regValue .r15 = stackPtr initial-120 ∧ (returnBoundary v).rip = 0x101fb1 ∧
      CalleePre v (returnBoundary initial) 0x10e6f0 32 65 3352 ∧
      SecretKeyFromBytes.Scalar.Nat256At v (v.regValue .rsi) d := by
  obtain ⟨v, one, stateV, effect, _⟩ := state.call_rel32_exact call outside 0x1fac 0xc73f rip
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (inProgram_of_textOffset 0xe6f0 (by decide))
  have push : pushAddr s = stackPtr initial - 352 := by
    rw [pushAddr, state.rsp, BitVec.sub_sub]
    rfl
  have ag : AgreesExcept [.reg 4, .mem (stackPtr initial - 352) 8, .rip] s v := by
    simpa only [pushEffect_components, push] using effect.agrees
  have srcV : v.regValue .rsi = stackPtr initial - 344 :=
    (ag.read (n := 64) (r := 6) (by simp)).trans src
  have dstV : v.regValue .rdi = stackPtr initial - 120 :=
    (ag.read (n := 64) (r := 7) (by simp)).trans dst
  have savedV : v.regValue .r15 = stackPtr initial - 120 :=
    (ag.read (n := 64) (r := 15) (by simp)).trans saved
  have ret : (returnBoundary v).rip = 0x101fb1 := (callEffect_stack effect).1
  have pre := CalleePre.of_stack_region call.stackAvailable.1 (call_stack_avoids call)
    outside pointLayout stateV.bindingsSupported stateV.machine stateV.directionFlag
    stateV.loaded stateV.allocated effect.rip stateV.rsp srcV dstV
    (by rw [ret]; exact inProgram_of_textOffset 0x1fb1 (by decide))
  have scalarV : SecretKeyFromBytes.Scalar.Nat256At v (v.regValue .rsi) d := by
    rw [srcV]
    refine ⟨scalar.1, ?_⟩
    intro i hi
    exact (push_bytes call.stackAvailable.1 ag (by decide) (by decide) i hi).trans
      (scalar.2 i hi)
  exact ⟨v,one,stateV,srcV,dstV,savedV,ret,pre,scalarV⟩

theorem point_call [bindings : Bindings]
    {initial s : RamState} {input : ByteArray} {slices : Array Input} {d : Nat}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x101fac) (src : s.regValue .rsi = stackPtr initial - 344)
    (dst : s.regValue .rdi = stackPtr initial - 120)
    (saved : s.regValue .r15 = stackPtr initial - 120)
    (scalar : SecretKeyFromBytes.Scalar.Nat256At s (stackPtr initial - 344) d) :
    ∃ t, State initial t 344 ∧ t.RIP = 0x101fb1 ∧
      t.regValue .r15 = stackPtr initial - 120 ∧
      Sec1.AffineAt t (stackPtr initial - 120) (Points.mul d Operations.domain.G) := by
  obtain ⟨v,_,stateV,_,dstV,savedV,ret,pre,scalarV⟩ := point_entry call state outside rip src dst saved scalar
  obtain ⟨t, result, point⟩ := PublicPoint.public_point_correct bindings v (returnBoundary initial) d pre scalarV
  exact ⟨t, stateV.after_callee call result dstV (by decide) (by decide) (by decide)
    (by decide), result.rip.trans ret,
    (result.calleeSaved .r15 (by simp)).trans savedV, dstV ▸ point⟩

def serializeLayout : StackCallLayout 3832 72 65 328 :=
  ⟨352, 120, 344, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

theorem serialize_entry [bindings : Bindings]
    {initial s : RamState} {input : ByteArray} {slices : Array Input}
    {point : Standards.SECG.ECC.Curve.Point}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x101fb9) (src : s.regValue .rsi = stackPtr initial - 120)
    (dst : s.regValue .rdi = stackPtr initial - 344) (rdx : s.regValue .rdx = 0)
    (affine : Sec1.AffineAt s (stackPtr initial - 120) point) :
    ∃ v, Advances (returnBoundary initial) 1 s v ∧ State initial v 352 ∧
      v.regValue .rsi = stackPtr initial-120 ∧ v.regValue .rdi = stackPtr initial-344 ∧
      (returnBoundary v).rip = 0x101fbe ∧ CalleePre v (returnBoundary initial) 0x110d70 72 65 328 ∧
      Sec1.AffineAt v (v.regValue .rsi) point ∧ v.regValue .rdx = 0 := by
  obtain ⟨v, one, stateV, effect, _⟩ := state.call_rel32_exact call outside 0x1fb9 0xedb2 rip
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (inProgram_of_textOffset 0x10d70 (by decide))
  have push : pushAddr s = stackPtr initial - 352 := by
    rw [pushAddr, state.rsp, BitVec.sub_sub]
    rfl
  have ag : AgreesExcept [.reg 4, .mem (stackPtr initial - 352) 8, .rip] s v := by
    simpa only [pushEffect_components, push] using effect.agrees
  have srcV : v.regValue .rsi = stackPtr initial - 120 :=
    (ag.read (n := 64) (r := 6) (by simp)).trans src
  have dstV : v.regValue .rdi = stackPtr initial - 344 :=
    (ag.read (n := 64) (r := 7) (by simp)).trans dst
  have rdxV : v.regValue .rdx = 0 := (ag.read (n := 64) (r := 2) (by simp)).trans rdx
  have ret : (returnBoundary v).rip = 0x101fbe := (callEffect_stack effect).1
  have pre := CalleePre.of_stack_region call.stackAvailable.1 (call_stack_avoids call)
    outside serializeLayout stateV.bindingsSupported stateV.machine stateV.directionFlag
    stateV.loaded stateV.allocated effect.rip stateV.rsp srcV dstV
    (by rw [ret]; exact inProgram_of_textOffset 0x1fbe (by decide))
  have affineV : Sec1.AffineAt v (v.regValue .rsi) point := by
    rw [srcV]
    exact affine.of_bytes_eq (push_bytes call.stackAvailable.1 ag (by decide) (by decide))
  exact ⟨v,one,stateV,srcV,dstV,ret,pre,affineV,rdxV⟩

theorem serialize_call [bindings : Bindings]
    {initial s : RamState} {input : ByteArray} {slices : Array Input}
    {point : Standards.SECG.ECC.Curve.Point}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x101fb9) (src : s.regValue .rsi = stackPtr initial - 120)
    (dst : s.regValue .rdi = stackPtr initial - 344) (rdx : s.regValue .rdx = 0)
    (affine : Sec1.AffineAt s (stackPtr initial - 120) point) :
    ∃ t, State initial t 344 ∧ t.RIP = 0x101fbe ∧
      (MemoryRegion.mk (stackPtr initial - 344).toNat 65).HasBytes t.external
        (Sec1Serialize.encodedPoint point) := by
  obtain ⟨v,_,stateV,_,dstV,ret,pre,affineV,rdxV⟩ := serialize_entry call state outside rip src dst rdx affine
  obtain ⟨t, result, _, encoded⟩ := Sec1Serialize.serializer_correct bindings v (returnBoundary initial) point pre affineV rdxV
  refine ⟨t, stateV.after_callee call result dstV (by decide) (by decide) (by decide)
    (by decide), result.rip.trans ret, ?_⟩
  simpa only [registerRegion, dstV] using encoded

end P256.Proofs.PublicKeyWrapper.Compute
