import ProvableZdr.Gate.Proof.Crypto.Operation
import LinuxUserProofs.Step.DataModel
import X86Proofs.Program.Entry

namespace ProvableZdr.Gate.Proof.CallSetup
open X86 X86.Helpers X86.UserProcess X86Proofs LinuxUserProofs Prelude Crypto
local instance entryBindings : Machine.Bindings := Platform.Profile.bindings 0

set_option maxRecDepth 4096

private def seed : Machine.RamState :=
  { Profile.initialState .user (fun _ => false) Machine.Ram.empty
      (Vector.replicate 16 0) 0 default 0x1000 0 with RFLAGS := 2, CR4 := 0x620 }

/-- The bare machine uses the gate's RIP and full register array, as well as its clear DF. -/
def entryState (s : LinuxUser.KernelState) (ram : Machine.Ram) : Machine.RamState :=
  { seed with GPR := s.GPR, RIP := s.RIP, external := ram }

theorem entry_direction (s : LinuxUser.KernelState) (ram : Machine.Ram) :
    (entryState s ram).RFLAGS.DF = 0 := by
  change dfBit (2#64) = 0
  decide +kernel

theorem entry_cr3 (s : LinuxUser.KernelState) (ram : Machine.Ram) :
    (entryState s ram).CR3 = 0x1000 := by rfl

private theorem controls (s : LinuxUser.KernelState) (ram : Machine.Ram) :
    SameControls seed (entryState s ram) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def wb : Memory_Type_Inputs := {
  IA32_MTRRCAP := 0, IA32_MTRR_DEF_TYPE := 0x806, IA32_PAT := 0x0606060606060606,
  MTRR_Fixed := Vector.replicate 11 0, MTRR_Base := Vector.replicate 256 0,
  MTRR_Mask := Vector.replicate 256 0, Memory_Physical_Address_Bits := 52, CR0 := 0x80010011,
  Processor_Is_Atom := false, CPUID_MTRR := true, CPUID_PAT := true, IA32_SMRR_PHYSBASE := 0,
  IA32_SMRR_PHYSMASK := 0, In_SMM := false }

private theorem address_mask (a : BitVec 64) (h : a.toNat < 2^32) :
    (a &&& 0xfff0000000000000#64 == 0#64) = true := by
  simp only [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases lo : i < 52
  · have clear : ∀ j : Fin 52, (0xfff0000000000000#64).getLsbD j = false := by decide
    simp [clear ⟨i, lo⟩]
  · have clear : a.getLsbD i = false := by
      rw [BitVec.getLsbD, Nat.testBit_lt_two_pow]
      exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
    simp [clear]

section
open scoped X86.Runtime.Syntax

private theorem wb_select (a : BitVec 64) (bound : a.toNat < 2^32) :
    Emulate_Get_Memory_Type wb a 0 = .ok ⟨false, .Memory_Type_Write_Back⟩ := by
  have pow52 : ((2 : Int) ** 52 : Except (Runtime.Error Empty) Int) = .ok (2^52) := rfl
  have no (b : Bool) : (b &&& false) = false := by cases b <;> rfl
  have yes : Runtime.assert true = (.ok () : Except (Runtime.Error Empty) Unit) := rfl
  have bindOk {ε α β : Type} (v : α) (f : α → Except ε β) : (Except.ok v >>= f) = f v := rfl
  unfold Emulate_Get_Memory_Type Emulate_Memory.SMRR_Matches Emulate_Memory.Normal_Type
    Emulate_Memory.MTRR_Type Emulate_Memory.Combine_PAT Emulate_Memory.Decode_MTRR
    Emulate_Memory.Supported_Type Emulate_Memory.Known_Type
  simp [wb, x86_runtime, pow52, address_mask a bound, yes, no, bindOk,
    show (true &&& true) = true from rfl, show (true ||| true) = true from rfl]
  rfl

end

private theorem writeBack : WriteBackMemoryType (Platform.Profile.bindings 0) seed 0 := by
  intro a low
  unfold Machine.Bindings.MemoryType.lookup Get_Memory_Type
  dsimp only
  have inputs : Emulate_Memory.Read_Type_Inputs.run seed = (.ok wb, seed) := by kernel_rfl
  rw [specM_bind_run _ _ inputs]
  split
  · next h => exact absurd h (by decide)
  · unfold Resolve_Memory_Type
    rw [wb_select a low]
    rfl

/-- With the identity page tables, the particular gate RAM is ready for the fixed CPU profile. -/
theorem machineReady (s : LinuxUser.KernelState) (ram : Machine.Ram)
    (pages : IdentityMappedMemory (entryState s ram)) : MachineReady (entryState s ram) := by
  let r := entryState s ram
  have features {f : CPUID_Feature} {b : Bool}
      (h : ReportsCPUFeature Machine.Bindings.processor seed f b) :
      ReportsCPUFeature Machine.Bindings.processor r f b :=
    reportsCPUFeature_of_sameControls (controls s ram) h
  have stride : UnitStringStride (Platform.Profile.bindings 0) := by
    intro σ cpu size count pos
    change Except.ok (min 1 count) = _
    rw [Int.min_eq_left (by omega)]
  refine ⟨⟨smrrUnblocked 0 r, writeBackMemoryType_of_sameControls (controls s ram) writeBack,
      stride, ⟨false, features (by unfold ReportsCPUFeature; decide +kernel)⟩⟩, ?_⟩
  refine ⟨?_, ?_, pages, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, (by decide : 0 ≤ seed.CPL ∧ seed.CPL ≤ 3),
      ?_, ?_, ?_, by decide +kernel, by decide +kernel, features ?_, features ?_, ?_, rfl⟩
    · change SupportedIntegerCR0 seed.CR0
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide⟩⟩
    · change SupportedIntegerCR4 seed.CR4
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide⟩, ⟨by decide⟩,
        ⟨by decide⟩, ⟨by decide⟩⟩
    · change SupportedIntegerEFER seed.IA32_EFER
      exact ⟨⟨by decide, by decide⟩, ⟨by decide⟩⟩
    · unfold ReportsCPUFeature; decide +kernel
    · unfold ReportsCPUFeature; decide +kernel
    · exact (⟨by decide⟩ : DR7.BreakpointsDisabled seed.DR7)
  · exact ⟨features (by unfold ReportsCPUFeature; decide +kernel),
      (⟨by decide, by decide⟩ : CR0.SSEEnabled seed.CR0),
      (⟨by decide, by decide⟩ : CR4.SSEEnabled seed.CR4)⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (⟨by decide⟩ : RFLAGS.TrapFlagClear 2),
      (⟨by decide⟩ : RFLAGS.ResumeFlagClear 2), rfl, rfl⟩

end ProvableZdr.Gate.Proof.CallSetup
