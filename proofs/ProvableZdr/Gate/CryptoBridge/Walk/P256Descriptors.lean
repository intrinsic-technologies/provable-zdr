import ProvableZdr.Gate.CryptoBridge.BodyRule
import ProvableZdr.Gate.CryptoBridge.AesGcm.MappedInput
import P256.Proofs.Program.WrapperInput

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Prelude Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

/-- Both observed one-word descriptor tables are readable on the raw RAM and watched in PID 1. -/
theorem singletonDescriptors {s initial input routine slices} (v : EntryView s initial) (fp : Footprint v .p256)
    (call : ValidCallWithSlices routine initial [input] slices)
    (args : slicesAt s (reg s .rdi) (reg s .rdx) [input])
    {regNo : Syntax.Reg} (which : regNo = .rdi ∨ regNo = .rdx) :
    MemReadable initial (initial.regValue regNo) 8 ∧
      ∀ j < 8, v.watch (initial.regValue regNo + BitVec.ofNat 64 j) := by
  obtain ⟨address, rfl, ptr, len, _⟩ := singleton_call_input call
  obtain ⟨va, _, vp, vl, _⟩ := args 0 input rfl
  have finish {regNo : Syntax.Reg} {value} (word : wordAt s (reg s regNo) value)
      (bound : (initial.regValue regNo).toNat + 8 < 2^32) :
      ∀ j < 8, v.watch (initial.regValue regNo + BitVec.ofNat 64 j) := by
    have tableBound : reg s regNo + 8 < 2^32 := by simpa only [reg, v.registers] using bound
    have mapped := fp.coversObserved word (by rw [littleBytes_size]; exact tableBound)
    intro j hj
    have read := mapped ⟨j, by simp only [littleBytes_size]; exact hj⟩
    change v.watch (BitVec.ofNat 64 (reg s regNo + j)) at read
    simpa only [reg, v.registers, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using read
  rcases which with rfl | rfl
  · exact ⟨word64_memReadable (by simpa [pointerTable, registerRegion, MemoryRegion.Bounded, Prelude.userAddressLimit] using call.inputsInMemory.pointerTableValid.2) ptr,
      finish (by simpa using vp) (by simpa [pointerTable, registerRegion, MemoryRegion.Bounded, Prelude.userAddressLimit] using call.inputsInMemory.pointerTableValid.2)⟩
  · exact ⟨word64_memReadable (by simpa [lengthTable, registerRegion, MemoryRegion.Bounded, Prelude.userAddressLimit] using call.inputsInMemory.lengthTableValid.2) len,
      finish (by simpa using vl) (by simpa [lengthTable, registerRegion, MemoryRegion.Bounded, Prelude.userAddressLimit] using call.inputsInMemory.lengthTableValid.2)⟩


end ProvableZdr.Gate.CryptoBridge.P256Body
