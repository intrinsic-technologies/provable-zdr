import P256.Spec.Program.Functions
import P256.Proofs.Program.WrapperInput
import P256.Proofs.Program.StackBuffer

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program
open P256.Proofs.Common.Instructions

theorem buffer_contains {initial : RamState}
    (stack : Stack.Valid initial 3832) {a : Nat}
    (contained : (MemoryRegion.mk (stackPtr initial - (208#64)).toNat 32).Contains a) :
    (Stack.region initial 3832).Contains a := by
  exact stack_buffer_contains stack (by decide) (by decide) contained

theorem buffer_bounded {initial : RamState} (stack : Stack.Valid initial 3832) :
    (MemoryRegion.mk (stackPtr initial - (208#64)).toNat 32).Bounded := by
  exact stack_buffer_bounded stack (by decide) (by decide)

theorem buffer_writable [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (grown : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome) :
    CrossPageStore.Writable s (stackPtr initial - (208#64)) 32 := by
  exact stack_buffer_writable call.stackAvailable.1 (call_stack_avoids call) grown
    (by decide) (by decide) (by decide)

theorem buffer_avoids [Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices) :
    (MemoryRegion.mk (stackPtr initial - (208#64)).toNat 32).Avoids
      (fun a => InProgram a ∨ InPageTables a) := by
  exact stack_buffer_avoids call.stackAvailable.1 (call_stack_avoids call)
    (by decide) (by decide)

theorem buffer_apart [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (size : input.size = 32)
    (source : s.regValue .rcx = memLoad initial.external (initial.regValue .rdi) 64) :
    RangeApart (stackPtr initial - (208#64)) 32 (s.regValue .rcx) 32 := by
  obtain ⟨address, slicesEq, _, _, _, bounded, _⟩ := singleton_call_input call
  subst slices
  have pointer : memLoad initial.external (initial.regValue .rdi) 64 = address := by
    simpa using input_pointer_memLoad call.inputsInMemory ⟨0, by simp⟩
  have src : s.regValue .rcx = address := source.trans pointer
  have sep := wrapper_read_disjoint call
    (region := (Input.mk address input).region) (by simp [readRegions])
    (callStack secretKeyPublicKey initial) (by simp [wrapperRegions])
  rw [src]
  intro i hi j hj eq
  apply sep (address + BitVec.ofNat 64 j).toNat
  · apply memoryRegion_contains_add bounded (len := 32) (Nat.le_refl _) _ hj
    change address.toNat + 32 ≤ address.toNat + input.size
    omega
  · rw [← eq]
    apply stack_contains_callStack
    exact buffer_contains call.stackAvailable.1
      (memoryRegion_contains_add (buffer_bounded call.stackAvailable.1)
        (Nat.le_refl _) (Nat.le_refl _) hi)

end P256.Proofs.PublicKeyWrapper.Entry
