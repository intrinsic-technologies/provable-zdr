import ProvableZdr.Gate.Proof.Crypto.Hkdf.SpillFrame
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking
import ProvableZdr.Gate.Proof.Crypto.KeyAccess

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Spec.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.ExtractCaller
attribute [local instance] bodyBindings

private theorem writable {initial s : RamState} {args : ExtractArgs} (valid : extractOp.valid initial args)
    {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills)
    (growth : ∀ a : BitVec 64, initial.external[a]?.isSome → s.external[a]?.isSome) :
    DataWritable s (stackPtr initial - 520 + site.displacement) 8 := by
  obtain ⟨_, call⟩ := valid
  have slot (offset : Nat) (capacity : offset ≤ 1792) (aligned : offset % 8 = 0) :
      DataWritable s (stackPtr initial - BitVec.ofNat 64 offset) 8 :=
    (CallFrame.stack_writable8 call.stack (call.stackSeparation.2 _ (by simp)).2 growth capacity aligned).writable
  have shifted (displacement : BitVec 64) (offset : Nat)
      (eq : -520 + displacement = -(BitVec.ofNat 64 offset)) :
      stackPtr initial - 520 + displacement = stackPtr initial - BitVec.ofNat 64 offset := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, eq]
  simp only [Spill.standardSpills, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rw [shifted _ 424 (by decide)]
    exact slot 424 (by decide) (by decide)
  · rw [shifted _ 408 (by decide)]
    exact slot 408 (by decide) (by decide)
  · rw [shifted _ 512 (by decide)]
    exact slot 512 (by decide) (by decide)
  · rw [shifted _ 416 (by decide)]
    exact slot 416 (by decide) (by decide)

/-- All four exact store operands have bare write permission on both reached machines. -/
theorem extractSpillWritable {r a p k b inside j origin} {args : ExtractArgs}
    (v : EntryView origin r) (machine : MachineReady r) (valid : extractOp.valid r args)
    (fp : Footprint v .hkdf) {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills)
    (reach : KeyReach HkdfBody.table inside b v.watch r (runnerRAM v) origin j a p k) :
    DataWritable a (stackPtr r - 520 + site.displacement) 8 ∧
      DataWritable p (stackPtr r - 520 + site.displacement) 8 := by
  have restricted := keyRunnerValid .extract (by decide) fp machine valid
  exact ⟨writable valid member (fun addr => (reach.backed addr).1),
    writable restricted member (fun addr => (reach.backed addr).2)⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
