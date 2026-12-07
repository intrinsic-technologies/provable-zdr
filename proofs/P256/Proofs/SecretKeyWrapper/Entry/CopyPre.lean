import P256.Proofs.SecretKeyWrapper.Entry.Guards
import P256.Proofs.SecretKeyWrapper.Copy.Interface

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem guarded_copy_pre [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input} (hcall : ValidCallWithSlices secretKeyFromBytes initial [input] slices)
    (entry : GuardedEntry initial s input) : CopyPre input s := by
  have hs : Stack.Valid initial 560 := hcall.stackAvailable.1
  have hr : MemReadable s ((stackPtr s + 72)) 32 := by
    rw [show stackPtr s + 72 = stackPtr initial - 144 by
      rw [entry.rsp]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact readable_of_grow (stack_sub_readable hs (by decide) (by decide)) entry.agrees.grow
  have hd : ((stackPtr s + 72)).toNat = (stackPtr initial).toNat - 144 := by
    rw [show stackPtr s + 72 = stackPtr initial - 144 by
      rw [entry.rsp]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact stack_sub_toNat hs (by decide)
  have hcontains {a : BitVec 64}
      (hc : (MemoryRegion.mk ((stackPtr s + 72)).toNat 32).Contains a.toNat) :
      (callStack secretKeyFromBytes initial).Contains a.toNat := by
    change ((stackPtr s + 72)).toNat ≤ a.toNat ∧ a.toNat < ((stackPtr s + 72)).toNat + 32 at hc
    rw [hd] at hc
    change (stackPtr initial).toNat - 560 ≤ a.toNat ∧
      a.toNat < (stackPtr initial).toNat - 560 +
        ((stackPtr initial).toNat + 16 - ((stackPtr initial).toNat - 560))
    have hn := stack_bounds hs
    constructor <;> omega
  have hav : (MemoryRegion.mk ((stackPtr s + 72)).toNat 32).Avoids
      (fun a => InProgram a ∨ InPageTables a) := by
    intro a ha
    exact (hcall.separation.2 (callStack secretKeyFromBytes initial) (by simp)).2 a (hcontains ha)
  have db : (MemoryRegion.mk ((stackPtr s + 72)).toNat 32).Bounded := by
    change ((stackPtr s + 72)).toNat + 32 < 2^32
    rw [hd]
    have hn := stack_bounds hs
    omega
  refine ⟨entry.rip, entry.sourceBounded, entry.sourceBytes, ?_, ?_, hav⟩
  · refine ⟨hr, tables_of_not_reserved (by decide) hr.low ?_⟩
    intro i hi hp
    apply hav ((stackPtr s + 72) + BitVec.ofNat 64 i) _ (.inr hp)
    exact memoryRegion_contains_add db (Nat.le_refl _) (Nat.le_refl _) hi
  · obtain ⟨address, he, hp, _, _, _, _⟩ := singleton_call_input hcall
    have ha : s.regValue .rsi = address := entry.sourceAddress.trans (word64_memLoad hp)
    have hm : (MemoryRegion.mk address.toNat 32) ∈ readRegions initial slices := by
      rw [he]
      simp [readRegions, Input.region, input_size hcall]
    have apart := (hcall.separation.2 (callStack secretKeyFromBytes initial) (by simp)).1 _ hm
    intro i hi j hj heq
    have dst := memoryRegion_contains_add db (Nat.le_refl _) (Nat.le_refl _) hi
    have src : (MemoryRegion.mk address.toNat 32).Contains
        (s.regValue .rsi + BitVec.ofNat 64 j).toNat := by
      have hb : (MemoryRegion.mk address.toNat 32).Bounded := by
        rw [← ha]
        exact entry.sourceBounded
      rw [ha]
      exact memoryRegion_contains_add hb (Nat.le_refl _) (Nat.le_refl _) hj
    apply apart _ src
    rw [← heq]
    exact hcontains dst

end P256.Proofs.SecretKeyWrapper
