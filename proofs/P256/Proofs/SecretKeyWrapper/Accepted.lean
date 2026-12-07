import P256.Proofs.SecretKeyWrapper.Pre
import P256.Proofs.SecretKeyWrapper.Epilogue
import P256.Proofs.SecretKeyWrapper.Reject
import P256.Proofs.SecretKeyFromBytes.Model

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem success_pre [bindings : Bindings] {initial : RamState} {input result : ByteArray}
    {slices : Array Input}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCallWithSlices secretKeyFromBytes initial [input] slices)
    (hmodel : Keys.secretFromBytes #[input] = some result) :
    Epilogue.Success.Pre initial := by
  have accepts : secretKeyFromBytes.accepts #[input] = true := by
    change (Keys.secretFromBytes #[input]).isSome = true
    rw [hmodel]
    rfl
  have hsize := SecretKeyFromBytes.secretKeyFromBytes_outputBytes hmodel
  have output : outputRegion secretKeyFromBytes initial [input] = registerRegion initial .rcx 40 := by
    change registerRegion initial .rcx (8 + secretKeyFromBytes.outputBytes #[input]) = _
    rw [hsize]
  have valid := hCall.outputInMemoryIfAccepted accepts
  have separate := hCall.outputSeparationIfAccepted accepts
  refine ⟨hCall.stackAvailable.1, ?_, ?_, ?_, ?_, outer_boundary hCall hMachine hBindings, ?_⟩
  · simpa only [ValidOutput, output] using valid.2.1
  · simpa only [ValidOutput, output] using valid.2.2
  · have hp := separate.1 ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
    change (outputRegion secretKeyFromBytes initial [input]).Disjoint
      (callStack secretKeyFromBytes initial) at hp
    rw [output] at hp
    intro a ha hb
    exact hp a ha (stack_contains_callStack hb)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [← output]
      exact (separate.2 _ (by simp)).2
    · exact call_stack_avoids (routine := secretKeyFromBytes) hCall
  · have hc := hCall.outputSufficesIfAccepted accepts
    change 8 + secretKeyFromBytes.outputBytes #[input] ≤ _ at hc
    rwa [hsize] at hc

theorem success_frame {initial s t : RamState} {input result : ByteArray}
    (pre : Epilogue.Success.Pre initial)
    (hmodel : Keys.secretFromBytes #[input] = some result)
    (frame : MemoryWriteFrame s t
      #v[registerRegion initial .rcx 40, Epilogue.Success.workRegion initial]) :
    MemoryWriteFrame s t
      #v[outputRegion secretKeyFromBytes initial [input], callStack secretKeyFromBytes initial] := by
  have hsize := SecretKeyFromBytes.secretKeyFromBytes_outputBytes hmodel
  have output : outputRegion secretKeyFromBytes initial [input] = registerRegion initial .rcx 40 := by
    change registerRegion initial .rcx (8 + secretKeyFromBytes.outputBytes #[input]) = _
    rw [hsize]
  intro a ha
  apply frame a
  intro r hr hin
  have hr' : r = registerRegion initial .rcx 40 ∨ r = Epilogue.Success.workRegion initial := by
    simpa using hr
  rcases hr' with rfl | rfl
  · apply ha (outputRegion secretKeyFromBytes initial [input]) (by simp)
    rwa [output]
  · exact ha (callStack secretKeyFromBytes initial) (by simp)
      (stack_contains_callStack (Epilogue.Success.work_stack pre hin))

theorem accept_from_entry [bindings : Bindings] {initial s : RamState}
    {input : ByteArray} {slices : Array Input} {d : Nat}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCallWithSlices secretKeyFromBytes initial [input] slices)
    (entry : InlineDecoded initial s input)
    (hmodel : Keys.secretOfBytes input = some d) : InlineResult initial input := by
  have model : Keys.secretFromBytes #[input] = some (Keys.octets32 d) := by
    change (Keys.secretOfBytes input).map Keys.octets32 = _
    rw [hmodel]
    rfl
  have pre := success_pre hBindings hMachine hCall model
  have hb := initial_boundary hCall hMachine hBindings
  obtain ⟨boundary, he, low, _⟩ := hCall.returnAddress
  rw [hb] at he
  cases he
  obtain ⟨rip,limb0,limb1,limb2,limb3⟩ : s.RIP = 0x101c1f ∧
      s.regValue .r15 = BitVec.ofNat 64 d ∧
      s.regValue .r12 = BitVec.ofNat 64 (d / 2^64) ∧
      s.regValue .r13 = BitVec.ofNat 64 (d / 2^128) ∧
      s.regValue .rbp = BitVec.ofNat 64 (d / 2^192) := by
    simpa only [hmodel] using entry.result
  obtain ⟨n,u,hu,hm,hbind,saved,df,status,frame,output⟩ :=
    Epilogue.accept pre (Epilogue.State.of_inline entry.toInlineState) low rip
      limb0 limb1 limb2 limb3
  obtain ⟨prior,execution⟩ := entry.execution
  obtain ⟨fuel,unique⟩ := (execution.returns hu).unique_of_boundary hb
  refine ⟨fuel,u,unique,hm,hbind,saved,df,?_⟩
  rw [model]
  refine ⟨status,?_,output⟩
  have widened := success_frame pre model frame
  intro a ha
  rw [widened a ?_]
  · apply entry.frame a
    intro r hr hc
    exact ha r (by simpa [wrapperRegions] using Or.inr hr) hc
  · intro r hr hc
    have hr' : r = outputRegion secretKeyFromBytes initial [input] ∨
        r = callStack secretKeyFromBytes initial := by simpa using hr
    rcases hr' with rfl | rfl
    · exact ha _ (by simp) hc
    · exact ha _ (by simp) hc

theorem inline_finish_correct (bindings : Bindings) : InlineFinishContract bindings := by
  intro initial s input hBindings hMachine hCall entry
  obtain ⟨slices,hCall⟩ := hCall
  cases hmodel : Keys.secretOfBytes input with
  | none => exact reject_from_entry hBindings hMachine hCall entry hmodel
  | some d => exact accept_from_entry hBindings hMachine hCall entry hmodel

end P256.Proofs.SecretKeyWrapper
