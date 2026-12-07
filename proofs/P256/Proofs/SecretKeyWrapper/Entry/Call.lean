import P256.Proofs.SecretKeyWrapper.Entry.Preserve
import P256.Proofs.SecretKeyWrapper.Copy

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem decoder_entry_of_copy [bindings : Bindings] {initial s t : RamState} {input : ByteArray}
    {slices : Array Input} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices secretKeyFromBytes initial [input] slices)
    (entry : GuardedEntry initial s input) (copy : CopyResult (returnBoundary initial) input s t) :
    InlineEntry initial t input := by
  have hs : Stack.Valid initial 560 := hcall.stackAvailable.1
  have total := entry.agrees.trans copy.agrees
  have grow := total.grow
  have bt := bindingsSupported_of_ready_agrees hb copy.ready total
  have mt := supportedMachine_of_ready_agrees hm copy.ready total
  have df := total.directionFlagClear
    (by simp [saveComponents, saveFrame, arenaComponents, guardComponents, copyComponents])
    hcall.directionFlagUnset
  have address : stackPtr s + 72 = stackPtr initial - 144 := by
    rw [entry.rsp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨fuel, run⟩ := entry.execution
  obtain ⟨n, runCopy⟩ := copy.execution
  refine ⟨⟨bt, mt, copy.loaded, df, copy.rsp.trans entry.rsp,
    (copy.agrees.read (n := 64) (r := 3) (by simp [copyComponents])).trans entry.output,
    (copy.agrees.read (n := 64) (r := 14) (by simp [copyComponents])).trans entry.capacity,
    ?_, ?_, grow, ?_⟩, ⟨fuel+n, run.trans runCopy⟩, copy.rip, ?_⟩
  · intro item member
    have bound : item.2 ≤ 48 := by
      simp only [savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (copy_preserves_saved hs entry copy bound).trans (entry.saved item member)
  · have word := copy_preserves_saved hs entry copy (offset := 0) (by decide)
    simp only [BitVec.sub_zero] at word
    exact word.trans entry.returnAddress
  · apply memoryWriteFrame_trans entry.frame
    apply copy.agrees.memoryWriteFrame
    intro c hc a hv
    simp only [copyComponents, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    all_goals try exact hv.elim
    refine ⟨callStack secretKeyFromBytes initial, by simp [wrapperRegions], ?_⟩
    rw [address] at hv
    exact stack_component_within (routine := secretKeyFromBytes) hs (offset := 144) (len := 32)
      (by decide) (by decide) hv
  · simpa only [address] using copy.bytes

end P256.Proofs.SecretKeyWrapper
