import ProvableZdr.Gate.CryptoBridge.Walk.P256Descriptors

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

/-- All bytes of the observed singleton argument remain watched at the pointer
read from the selected entry RAM's descriptor. -/
theorem singletonPayloadWatch {s initial routine slices input base} (v : EntryView s initial) (fp : Footprint v .p256)
    (call : ValidCallWithSlices routine initial [input] slices) (args : slicesAt s (reg s .rdi) (reg s .rdx) [input])
    (pointerWord : base = memLoad initial.external (initial.regValue .rdi) 64) (fit : base.toNat + input.size < 2^32) :
    ∀ j < input.size, v.watch (base + BitVec.ofNat 64 j) := by
  obtain ⟨_, shape, _⟩ := singleton_call_input call
  have tableBound := call.inputsInMemory.pointerTableValid.2
  rw [shape] at tableBound
  have low : reg s .rdi + 8 < 2^32 := by
    change (initial.regValue .rdi).toNat + 8 < 2^32 at tableBound
    rw [v.registers] at tableBound
    exact tableBound
  obtain ⟨addr, bound, word, _, payload⟩ := args 0 input (by rfl)
  have wordAtEntry : wordAt s (reg s .rdi) addr := by simpa using word
  have pointerCover : v.Covers ⟨reg s .rdi, 8⟩ := by
    have all := fp.coversObserved wordAtEntry (by rw [littleBytes_size]; exact low)
    simpa only [littleBytes_size] using all
  have pointer := v.word wordAtEntry pointerCover
  have raw : (Prelude.MemoryRegion.mk (initial.regValue .rdi).toNat 8).Word64At initial.external
      (BitVec.ofNat 64 addr) := by
    simpa only [reg, v.registers] using pointer
  have address := pointerWord.trans (word64_memLoad raw)
  have natural : base.toNat = addr := by
    rw [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have bounded : addr + input.size < 2^32 := by
    rw [← natural]
    exact fit
  have watch := fp.coversObserved payload bounded
  intro j hj
  have found := watch ⟨j,hj⟩
  simpa only [address, BitVec.ofNat_add] using found

end ProvableZdr.Gate.CryptoBridge.P256Body
