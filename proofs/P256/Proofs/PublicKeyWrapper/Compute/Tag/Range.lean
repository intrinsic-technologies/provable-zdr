import P256.Spec
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Status
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Load
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Correct
import P256.Proofs.SecretKeyFromBytes.Arithmetic
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Decode

set_option autoImplicit false

open P256.Proofs.Program (CalleePre programLoaded_codeIn programText_slice readyToStep)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Proofs.Program
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At BorrowSlotPre compareFrame compareInput limbs_ofNat_toNat)

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure ComparedState [Bindings] (initial s : RamState) (input : ByteArray) : Prop extends
    State initial s 344 where
  rip : s.RIP = 0x101ef3
  valid : s.regValue .rdi = if Arith.uint input < Operations.domain.n then 1 else 0
  limb0 : s.regValue .r15 = BitVec.ofNat 64 (Arith.uint input)
  limb1 : s.regValue .r12 = BitVec.ofNat 64 (Arith.uint input / 2^64)
  limb2 : s.regValue .r13 = BitVec.ofNat 64 (Arith.uint input / 2^128)
  limb3 : s.regValue .rbp = BitVec.ofNat 64 (Arith.uint input / 2^192)

theorem scalar_range_exact [Bindings] {s u : RamState} {input : ByteArray} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey s [input] slices)
    (state : DecodedState s u input) (hout : ¬ InProgram (returnBoundary s).rip) :
    ∃ t, Advances (returnBoundary s) 48 u t ∧ ComparedState s t input := by
  obtain ⟨v, runV, readyV, ripV, agreesV⟩ := scalar_status
    (readyToStep state.machine state.bindingsSupported) state.loaded state.rip state.status hout
  have stateV := state.toState.after_effect call runV readyV agreesV
    (by simp [WritesWithin,Component.Covers])
    ((agreesV.read (n:=64) (r:=4) (by simp)).trans state.rsp) (by simp) (by simp)
  have memoryV : v.external = u.external := agreesV.external (by simp [Component.Covers])
  have valueV : Nat256At v (stackPtr s - 176) (Arith.uint input) := by
    exact ⟨state.value.1, fun i hi => by rw [memoryV]; exact state.value.2 i hi⟩
  have preV : LoadPre v := by
    refine ⟨ripV, ?_⟩
    intro off ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    all_goals exact stateV.stack_readable call (by decide)
  obtain ⟨w, runW, readyW, _, effectW, _⟩ := scalar_load_checked (returnBoundary s) hout _
    (_root_.Crypto.BlockRow.ignore publicLoadRows).checked v readyV
    (programText_slice (programLoaded_codeIn stateV.loaded) 0x1e34 loadBytesCode
      (by decide +kernel) (by decide +kernel)) preV
  have stateW := stateV.after_effect call runW readyW effectW.agrees
    (by simp [loadEffect,Effect.components,WritesWithin,Component.Covers])
    ((effectW.agrees.read (n:=64) (r:=4) (by simp [loadEffect,Effect.components])).trans stateV.rsp)
    (by simp [loadEffect,Effect.components]) (by simp [loadEffect,Effect.components])
  have limb (j : Nat) (hj : j < 4) :
      (Operand.mem (stackPtr v + BitVec.ofNat 64 (168 + 8*j)) : Operand 64).read v =
        BitVec.ofNat 64 (Arith.uint input / 2^(64*j)) := by
    have ha : stackPtr v + BitVec.ofNat 64 (168 + 8*j) =
        stackPtr s - 176 + BitVec.ofNat 64 (8*j) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have hb : stackPtr v + 168#64 = stackPtr s - 176 :=
        ScalarFrame.scalar_stack_address stateV.rsp (offset := 168) (by decide) (by decide)
      rw [hb]
    rw [ha]
    exact valueV.memLoad_limb j hj
  have w0 : w.regValue .r15 = BitVec.ofNat 64 (Arith.uint input) :=
    effectW.writes.1.trans (by simpa only [Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.add_zero, BitVec.ofNat_eq_ofNat] using (limb 0 (by decide)))
  have w1 : w.regValue .r12 = BitVec.ofNat 64 (Arith.uint input / 2^64) :=
    effectW.writes.2.1.trans (limb 1 (by decide))
  have w2 : w.regValue .r13 = BitVec.ofNat 64 (Arith.uint input / 2^128) :=
    effectW.writes.2.2.1.trans (limb 2 (by decide))
  have w3 : w.regValue .rbp = BitVec.ofNat 64 (Arith.uint input / 2^192) :=
    effectW.writes.2.2.2.trans (limb 3 (by decide))
  have number : (compareInput w).toNat = Arith.uint input := by
    change (w.regValue .r15).toNat + 2^64 * ((w.regValue .r12).toNat +
      2^64 * ((w.regValue .r13).toNat + 2^64 * (w.regValue .rbp).toNat)) = _
    rw [w0, w1, w2, w3]
    exact limbs_ofNat_toNat (Arith.uint input) valueV.1

  have preW : BorrowSlotPre 0x101e54 w := by
    refine ⟨effectW.rip,?_,?_⟩
    · rw [stateW.rsp]
      exact writable_of_grow (stack_sub_writable8 call.stackAvailable.1
        (fun a ha hp => call_stack_avoids call a ha (.inr hp))
        (offset:=344) (by decide) (by decide)) stateW.allocated
    · intro a ha hin
      apply (call.separation.2 (callStack secretKeyPublicKey s) (by simp)).2 a ?_ (.inl hin)
      rw [stateW.rsp] at ha
      exact stack_component_within call.stackAvailable.1 (offset:=344) (by decide) (by decide) ha
  obtain ⟨t, runT, readyT, _, preT, agreesT, validT⟩ :=
    compare_correct_exact hout readyW stateW.loaded preW
  have writesT : WritesWithin (compareFrame w) #v[workRegion s] := by
    intro c hc a hv
    simp only [compareFrame, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact hv.elim
    rw [stateW.rsp] at hv
    exact ⟨workRegion s,by simp,work_contains call.stackAvailable.1 (offset:=344) (by decide) (by decide) hv⟩
  have stateT := stateW.after_effect call runT readyT agreesT writesT
    ((agreesT.read (n:=64) (r:=4) (by simp [compareFrame])).trans stateW.rsp)
    (by simp [compareFrame]) (by simp [compareFrame])
  refine ⟨t,(runV.trans runW).trans runT,stateT,preT.rip,?_,?_,?_,?_,?_⟩
  · simpa only [number] using validT
  · exact (agreesT.read (n := 64) (r := 15) (by simp [compareFrame])).trans w0
  · exact (agreesT.read (n := 64) (r := 12) (by simp [compareFrame])).trans w1
  · exact (agreesT.read (n := 64) (r := 13) (by simp [compareFrame])).trans w2
  · exact (agreesT.read (n := 64) (r := 5) (by simp [compareFrame])).trans w3

theorem scalar_range [Bindings] {s u : RamState} {input : ByteArray} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey s [input] slices)
    (state : DecodedState s u input) (hout : ¬ InProgram (returnBoundary s).rip) :
    ∃ t, ComparedState s t input := by
  obtain ⟨t,_,compared⟩ := scalar_range_exact call state hout
  exact ⟨t,compared⟩

end P256.Proofs.PublicKeyWrapper.Compute.Tag
