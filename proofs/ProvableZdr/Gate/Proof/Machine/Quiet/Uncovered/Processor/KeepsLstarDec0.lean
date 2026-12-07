import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsLstarWalk

/-! # `IA32_LSTAR` preservation for `Handle_Exception`, `Decode_Prefixes`, and `strictEligible` legacy-0 opcodes -/

namespace ProvableZdr.Gate.Proof.Census.KeepsLstar.Dec0

open X86 X86.Runtime X86.Helpers
open ProvableZdr.Gate.Proof.Census.KeepsLstar

#keeps_lstar X86.CPUID_LAM
#keeps_lstar X86.Helpers.In_64Bit_Mode
#keeps_lstar X86.Helpers.Set_Canonical_Wrt_Paging_Mode
#keeps_lstar X86.Helpers.Handle_Multiple_Exceptions
#keeps_lstar X86.Helpers.Handle_Vectored_Event.interpreted
#keeps_lstar X86.CR2.assign
#keeps_lstar X86.Double_Fault_Contributory_Exception.assign
#keeps_lstar X86.DR7.setGD
#keeps_lstar X86.IA32_DEBUGCTL.setLBR
#keeps_lstar X86.IA32_DEBUGCTL.setBTF
#keeps_lstar X86.Concurrent_Exception.setvector
#keeps_lstar X86.Concurrent_Exception.setvalid

theorem _root_.ProvableZdr.Gate.Proof.Census.KeepsLstar.Thm.X86.Helpers.Handle_Exception
    {σ : Type}
    [inst0 : X86.Get_CPUID_Value.Binding σ]
    [inst1 : X86.Helpers.Handle_Vectored_Event.Semantics σ]
    [inst2 : X86.Accelerate (X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]
    (vector : Int) (linear_address : Bits 64) (error_code : Bits 32)
    (h0 : ∀ leaf subleaf, Keeps (inst0.call leaf subleaf))
    (h1 : ∀ ev vec err ip, Keeps (inst1.call ev vec err ip)) :
    PKeeps (Handle_Exception (σ := σ) vector linear_address error_code) := by
  refine Handle_Exception.fixpoint_induct
    (fun f => ∀ v a e, PKeeps (f v a e)) admissible_pkeeps3 ?_ vector linear_address error_code
  intro f ih v a e
  keeps_lstar

#keeps_lstar X86.Helpers.In_PVI_Mode
#keeps_lstar X86.Helpers.In_VME_Mode
#keeps_lstar X86.Helpers.Clear_Debug_Traps
#keeps_lstar X86.Helpers.Check_Debug_Traps.source
#keeps_lstar X86.Helpers.Handle_Asynchronous_Event.source
#keeps_lstar X86.Helpers.Decode_Prefixes

#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_00
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_01
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_02
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_03
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_04
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_05
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_08
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_09
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_0A
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_0B
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_0C
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_0D
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_10
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_11
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_12
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_13
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_14
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_15
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_18
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_19
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_1A
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_1B
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_1C
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_1D
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_20
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_21
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_22
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_23
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_24
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_25
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_28
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_29
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_2A
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_2B
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_2C
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_2D
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_30
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_31
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_32
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_33
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_34
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_35
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_38
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_39
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_3A
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_3B
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_3C
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_3D
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_50
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_51
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_52
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_53
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_54
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_55
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_56
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_57
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_58
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_59
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_5A
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_5B
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_5C
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_5D
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_5E
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_5F
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_63
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_68
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_69
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_6A
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_6B
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_70
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_71
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_72
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_73
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_74
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_75
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_76
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_77
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_78
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_79
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_7A
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_7B
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_7C
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_7D
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_7E
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_7F
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_80
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_81
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_83
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_84
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_85
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_88
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_89
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_8A
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_8B
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_8D
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_90
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_A4
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_A5
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_A8
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_A9
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_AA
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_AB
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B0
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B1
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B2
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B3
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B4
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B5
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B6
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B7
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B8
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_B9
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_BA
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_BB
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_BC
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_BD
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_BE
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_BF
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_C0
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_C1
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_C3
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_C6
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_C7
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_D0
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_D1
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_D2
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_D3
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_E8
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_E9
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_EB
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_F6
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_F7
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_FE
#keeps_lstar X86.Helpers.Decode_Legacy_0_Opcode_FF

end ProvableZdr.Gate.Proof.Census.KeepsLstar.Dec0
