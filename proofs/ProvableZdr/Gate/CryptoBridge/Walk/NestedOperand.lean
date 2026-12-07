import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking
import ProvableZdr.Gate.Proof.Crypto.BodyDeployment
import P256.Proofs.Program.Stack

namespace ProvableZdr.Gate.Proof.Crypto
open CryptoBridge Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Read a slice of an originally allocated callee argument at a later
interleaved tick. The watched bytes and the raw read guard refer to the same
operand, including unaligned slices. -/
theorem KeyReach.regionOperand {text} {table : BodyTable text} {inside b origin initial j r p k before callee}
    {v : EntryView origin initial}
    (here : KeyReach table inside b v.watch initial (runnerRAM v) origin j r p k)
    (entry : Advances b before initial callee) (past : before ≤ j) {base : BitVec 64} {size offset bytes : Nat}
    (bound : (MemoryRegion.mk base.toNat size).Bounded)
    (alloc : (MemoryRegion.mk base.toNat size).Allocated callee.external)
    (cover : v.Covers (MemoryRegion.mk base.toNat size)) (fits : offset+bytes ≤ size) :
    MemReadable r (base + BitVec.ofNat 64 offset) bytes ∧
      ∀ i < bytes, v.watch (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  have low : base.toNat + size < 2^32 := bound
  have off : (BitVec.ofNat 64 offset).toNat = offset := Nat.mod_eq_of_lt (by omega)
  have addr : (base + BitVec.ofNat 64 offset).toNat = base.toNat+offset := by
    rw [BitVec.toNat_add_of_lt (by rw [off]; omega),off]
  constructor
  · apply readable_of_grow _ (here.backedSince entry past)
    refine memoryRegion_memReadable bound alloc ?_ ?_
    · rw [addr]; exact Nat.le_add_right _ _
    · rw [addr]; change base.toNat+offset+bytes ≤ base.toNat+size; omega
  · intro i short
    have watched := cover ⟨offset+i,by change offset+i < size; omega⟩
    simpa only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc] using watched

end ProvableZdr.Gate.Proof.Crypto
