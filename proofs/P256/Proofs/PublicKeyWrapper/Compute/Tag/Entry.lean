import P256.Proofs.PublicKeyWrapper.Compute.Tag.Support
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Setup
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Zero
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Arguments

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

structure ReadEntry [Bindings] (initial s : RamState) (input : ByteArray) : Prop extends
    State initial s 344 where
  rip : s.RIP = 0x101e27
  source : s.regValue .rdi = stackPtr initial - 208
  destination : s.regValue .rdx = stackPtr initial - 176
  count : s.regValue .rsi = 32
  limbs : s.regValue .rcx = 4
  bits : s.regValue .r8 = 256
  inputBytes : (MemoryRegion.mk (stackPtr initial - 208).toNat 32).HasBytes s.external input

theorem decoder_entry_exact [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (entry : DecoderEntry initial s input) (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, Advances (returnBoundary initial) 10 s t ∧ ReadEntry initial t input := by
  have state := entry.toState
  obtain ⟨v,runV,readyV,_,effectV,_⟩ := Entry.setup_correct_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore Entry.setupRows).checked s
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x1dcf Entry.setupBytes
      (by decide +kernel) (by decide +kernel))
    ⟨entry.rip,state.stack_writable call (by decide) (by decide),
      fun _ _ h => state.stack_code call (by decide) h⟩
  have writesV : WritesWithin (Entry.setupEffect s).components #v[workRegion initial] := by
    intro c hc a ha
    simp only [Entry.setupEffect,Effect.components,List.map_cons,List.map_nil,
      Write.component,Operand.component,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨workRegion initial,by simp,stack_within call.stackAvailable.1 state (by decide) ha⟩
    · exact ha.elim
  have stateV := state.after_effect call runV readyV effectV.agrees writesV
    ((effectV.agrees.read (n := 64) (r := 4) (by simp [Entry.setupEffect,Effect.components])).trans state.rsp)
    (by simp [Entry.setupEffect,Effect.components]) (by simp [Entry.setupEffect,Effect.components])
  have preW : Entry.ZeroPre v := by
    refine ⟨effectV.rip, ?_, ?_⟩
    · intro off ho
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      all_goals exact stateV.stack_writable call (by decide) (by decide)
    · intro off ho pc size hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      all_goals exact stateV.stack_code call (by decide) hb
  obtain ⟨w,runW,readyW,_,effectW,_⟩ := Entry.zero_correct_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore Entry.zeroRows).checked v readyV
    (programText_slice (programLoaded_codeIn stateV.loaded) 0x1dd7 Entry.zeroBytes
      (by decide +kernel) (by decide +kernel)) preW
  have writesW : WritesWithin (Entry.zeroEffect v).components #v[workRegion initial] := by
    intro c hc a ha
    simp only [Entry.zeroEffect,Effect.components,List.map_cons,List.map_nil,
      Write.component,Operand.component,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl) | rfl
    all_goals try exact ha.elim
    all_goals exact ⟨workRegion initial,by simp,stack_within call.stackAvailable.1 stateV (by decide) ha⟩
  have stateW := stateV.after_effect call runW readyW effectW.agrees writesW
    ((effectW.agrees.read (n := 64) (r := 4) (by simp [Entry.zeroEffect,Effect.components])).trans stateV.rsp)
    (by simp [Entry.zeroEffect,Effect.components]) (by simp [Entry.zeroEffect,Effect.components])
  obtain ⟨t,runT,readyT,_,effectT,_⟩ := Entry.argument_correct_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore Entry.argumentRows).checked w readyW
    (programText_slice (programLoaded_codeIn stateW.loaded) 0x1e07 Entry.argumentBytes
      (by decide +kernel) (by decide +kernel)) effectW.rip
  have stateT := stateW.after_effect call runT readyT effectT.agrees
    (by simp [Entry.argumentEffect,Effect.components,WritesWithin,Component.Covers])
    ((effectT.agrees.read (n := 64) (r := 4) (by simp [Entry.argumentEffect,Effect.components])).trans stateW.rsp)
    (by simp [Entry.argumentEffect,Effect.components]) (by simp [Entry.argumentEffect,Effect.components])
  refine ⟨t, (runV.trans runW).trans runT, stateT, effectT.rip, ?_, ?_, effectT.writes.2.2.1,
    effectT.writes.2.2.2.1, effectT.writes.2.2.2.2, ?_⟩
  · exact effectT.writes.1.trans (ScalarFrame.scalar_stack_address stateW.rsp (by decide) (by decide))
  · exact effectT.writes.2.1.trans (ScalarFrame.scalar_stack_address stateW.rsp (by decide) (by decide))
  · apply hasBytes_agrees_apart ((effectV.agrees.trans effectW.agrees).trans effectT.agrees) _ entry.inputBytes
    intro a len ha
    simp only [Entry.setupEffect,Entry.zeroEffect,Entry.argumentEffect,Effect.components,
      List.map_cons,List.map_nil,Write.component,Operand.component,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with ((ha | ha) | (ha | ha | ha | ha) | ha) | (ha | ha | ha | ha | ha) | ha
    all_goals try cases ha
    · simpa only [state.rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd] using
        (stack_sub_apart call.stackAvailable.1 (a := 276) (b := 208) (na := 4) (nb := 32)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · simpa only [stateV.rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd] using
        (stack_sub_apart call.stackAvailable.1 (a := 152) (b := 208) (na := 8) (nb := 32)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · simpa only [stateV.rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd] using
        (stack_sub_apart call.stackAvailable.1 (a := 160) (b := 208) (na := 8) (nb := 32)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · simpa only [stateV.rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd] using
        (stack_sub_apart call.stackAvailable.1 (a := 168) (b := 208) (na := 8) (nb := 32)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · simpa only [stateV.rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd] using
        (stack_sub_apart call.stackAvailable.1 (a := 176) (b := 208) (na := 8) (nb := 32)
          (by decide) (by decide) (by decide) (by decide) (by decide))

theorem decoder_entry [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (entry : DecoderEntry initial s input) (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, ReadEntry initial t input := by
  obtain ⟨t,_,post⟩ := decoder_entry_exact call entry outside
  exact ⟨t,post⟩

end P256.Proofs.PublicKeyWrapper.Compute.Tag
