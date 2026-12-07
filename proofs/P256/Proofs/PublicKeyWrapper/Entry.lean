import P256.Proofs.PublicKeyWrapper.Entry.Prologue
import P256.Proofs.PublicKeyWrapper.Entry.Copy
import P256.Proofs.PublicKeyWrapper.Entry.Buffer
import P256.Proofs.PublicKeyWrapper.State
import P256.Proofs.PublicKeyWrapper.Model

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program Entry

theorem guarded_copy_pre [Bindings] {initial s : RamState} {input : ByteArray} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices) (hs : GuardedEntry initial s input) :
    CopyPre input s := by
  have size := ((arguments_iff input).mp call.argumentsValid).1
  have address : stackPtr s + 136 = stackPtr initial - 208 := by
    rw [hs.rsp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨hs.rip, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [size] using hs.sourceBounded
  · simpa only [size] using hs.sourceBytes
  · rw [address]
    exact buffer_writable call hs.agrees.grow
  · rw [address]
    exact buffer_apart call size hs.sourceAddress
  · rw [address]
    exact buffer_avoids call

theorem entry_correct_exact [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices) :
    ∃ t, Advances (returnBoundary initial) 37 initial t ∧ DecoderEntry initial t input := by
  obtain ⟨s, path, hs, _⟩ := guards_correct_exact hb hm call
  have state : State initial s 344 := by
    refine ⟨hs.execution, bindingsSupported_of_ready_agrees hb hs.ready hs.agrees,
      supportedMachine_of_ready_agrees hm hs.ready hs.agrees, hs.loaded,
      hs.agrees.directionFlagClear (by simp [saveComponents, arenaComponents, guardComponents])
        call.directionFlagUnset,
      hs.rsp, hs.output, hs.capacity, hs.savedRbx, hs.savedR14, hs.savedR15,
      hs.returnAddress, hs.otherRegisters, hs.agrees.grow, hs.frame⟩
  have address : stackPtr s + 136 = stackPtr initial - 208 := by
    rw [hs.rsp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have pre := guarded_copy_pre call hs
  have outside := outer_boundary call hm hb
  obtain ⟨u, run, copied⟩ := copy_correct_exact hs.ready hs.loaded outside pre
  have stateU : State initial u 344 := state.after_effect call run copied.ready copied.agrees
    (by
      intro c hc a ha
      simp only [copyComponents, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      all_goals try exact ha.elim
      refine ⟨workRegion initial, by simp, ?_⟩
      rw [address] at ha
      exact work_contains call.stackAvailable.1 (by decide) (by decide) ha)
    (copied.rsp.trans state.rsp) (by simp [copyComponents]) (by simp [copyComponents])
  exact ⟨u, path.trans run, stateU, copied.rip, by simpa only [address] using copied.bytes⟩

theorem entry_correct [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices) :
    ∃ t, DecoderEntry initial t input := by
  obtain ⟨t,_,result⟩ := entry_correct_exact hb hm call
  exact ⟨t,result⟩

end P256.Proofs.PublicKeyWrapper
