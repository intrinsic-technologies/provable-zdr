import P256.Proofs.PublicKeyWrapper.Finish.Tag.Branch
import P256.Proofs.PublicKeyWrapper.Finish.Tag.Lookup
import P256.Proofs.PublicKeyWrapper.Finish.Tag.Prepare
import P256.Proofs.PublicKeyWrapper.Finish.Memory
import P256.Proofs.PublicKeyWrapper.Model

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

/-- The uncompressed SEC1 result supplies the byte tested by the first finish branch. -/
theorem serializedWord [Bindings] {initial s : RamState} {input : ByteArray} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices) (serialized : Serialized initial s input) :
    memLoad s.external (stackPtr s+0) 8 = 4 := by
  have state := serialized.toState
  have size : (Keys.publicKeyOfSecret #[input]).size = 65 := serialized.bytes.1
  obtain ⟨_,positive,bound⟩ := (arguments_iff input).mp call.argumentsValid
  have tag := output_tag input positive bound
  rw [Array.getElem?_eq_getElem (by change 0 < (Keys.publicKeyOfSecret #[input]).size; rw [size]; decide)] at tag
  have address : stackPtr s+0 = stackPtr initial-344 := by
    rw [state.rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have byte : s.external[stackPtr s+0]? = some 4 := by
    have h := serialized.bytes.2 ⟨0,by rw [size]; decide⟩
    change s.external[BitVec.ofNat 64 ((stackPtr initial-344).toNat+0)]? = _ at h
    simp only [Nat.add_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
    rw [address]
    exact h.trans tag
  apply Bytes.memLoad (n := 8) _ (by decide) (by decide)
  intro i hi
  have eq : i = 0 := by omega
  subst i
  change s.external[stackPtr s+0+0]? = some 4
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using byte

theorem tag_correct_exact [bindings : Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (serialized : Serialized initial s input) :
    ∃ t, Advances (returnBoundary initial) 15 s t ∧ State initial t 344 ∧ t.RIP = 0x102025 ∧
      t.regValue .rdi = initial.regValue .rcx+8 ∧ t.regValue .rsi = stackPtr initial-344 ∧
      t.regValue .rdx = 65 ∧ t.regValue .r15 = 65 ∧ t.external = s.external := by
  have state := serialized.toState
  have size : (Keys.publicKeyOfSecret #[input]).size = 65 := serialized.bytes.1
  have pre := pre_of_call call size
  have outside := outer_boundary call hm hb
  have word := serializedWord call serialized
  obtain ⟨a,ha,ra,ripa,cxa,aga⟩ := Tag.tag_branch
    (readyToStep state.machine state.bindingsSupported) state.loaded outside serialized.rip
    (state.stack_readable call (by decide)) word
  have ma := aga.external (by simp [Component.Covers])
  have loadedA : ProgramLoaded a := by simpa only [ProgramLoaded,ma] using state.loaded
  obtain ⟨b,hb',rb,ripb,lenb,agb⟩ := Tag.lookup ra loadedA outside ripa cxa
  have mb := (aga.trans agb).external (by simp [Component.Covers])
  have loadedB : ProgramLoaded b := by simpa only [ProgramLoaded,mb] using state.loaded
  have capacityB : 73 ≤ (b.regValue .r14).toNat := by
    have keep : b.regValue .r14 = initial.regValue .r8 :=
      ((aga.trans agb).read (n := 64) (r := 14) (by simp)).trans state.capacity
    rw [keep]
    exact pre.capacity
  obtain ⟨t,ht,rt,ript,dst,src,cnt,agt⟩ := Tag.prepare rb loadedB outside ripb lenb capacityB
  have ag : AgreesExcept [.reg 0,.reg 1,.reg 2,.reg 6,.reg 7,.reg 15,.flags,.rip] s t :=
    ((aga.trans agb).trans agt).mono (by simp)
  have final := state.after_effect call ((ha.trans hb').trans ht) rt ag
    (by simp [WritesWithin,Component.Covers])
    ((ag.read (n := 64) (r := 4) (by simp)).trans state.rsp) (by simp) (by simp)
  refine ⟨t,(ha.trans hb').trans ht,final,ript,?_,?_,cnt,(agt.read (n := 64) (r := 15) (by simp)).trans lenb,
    ag.external (by simp [Component.Covers])⟩
  · have keep : b.regValue .rbx = initial.regValue .rcx :=
      ((aga.trans agb).read (n := 64) (r := 3) (by simp)).trans state.output
    exact dst.trans (congrArg (fun v : BitVec 64 => v+8) keep)
  · have keep : stackPtr b = stackPtr s := (aga.trans agb).read (n := 64) (r := 4) (by simp)
    exact src.trans (keep.trans state.rsp)

theorem tag_correct [bindings : Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (serialized : Serialized initial s input) :
    ∃ t, State initial t 344 ∧ t.RIP = 0x102025 ∧
      t.regValue .rdi = initial.regValue .rcx+8 ∧ t.regValue .rsi = stackPtr initial-344 ∧
      t.regValue .rdx = 65 ∧ t.regValue .r15 = 65 ∧ t.external = s.external := by
  obtain ⟨t,_,state,post⟩ := tag_correct_exact hb hm call serialized
  exact ⟨t,state,post⟩

end P256.Proofs.PublicKeyWrapper.Finish
