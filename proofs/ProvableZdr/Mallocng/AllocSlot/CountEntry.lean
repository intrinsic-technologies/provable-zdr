import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.NtfRelease
import ProvableZdr.Llama2c.Img.Evals193

/-! Count selection after a successful allocation of a group meta. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

private theorem count_classes_rip : place_alloc_slot.pc Fn.alloc_slot.code 605 + 7 +
    BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 19) = sizeClassesAddr := by decide +kernel

private theorem mediumBranch : ∀ sc, sc < 48 →
    let f := cmpSpec ((BitVec.ofNat 64 sc).setWidth 32) 8
    (!(f.ZF || f.SF != f.OF)) = decide (9 ≤ sc) := by decide +kernel

/-- Block 133 loads the class's unrestricted usage counter and the saved request, then
selects the three-column or medium count table. Both class registers remain available. -/
theorem b133_count {E H m} (v : Regs) (s : List (Frame KernelData)) (sc : Nat) (hs : sc < 48)
    (mem : HeapMem E m H) (ctx : word v 15 = ctxAddr)
    (cls : word v 12 = BitVec.ofNat 64 sc) (index : word v 14 = BitVec.ofNat 64 sc)
    (request : Readable m (word v 4 + 16) 8) :
    ∃ u, (blk 133 Fn.alloc_slot.b133 v m s).blockStep image =
        .next (if 9 ≤ sc then blk 34 Fn.alloc_slot.b34 u m s else blk 134 Fn.alloc_slot.b134 u m s) ∧
      word u 1 = memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64 ∧
      word u 7 = memLoad m (word v 4 + 16) 64 ∧ word u 8 = sizeClassesAddr ∧
      ∀ i (hi : i < Reg.count), i ≠ 1 → i ≠ 7 → i ≠ 8 → i ≠ 19 → i ≠ 20 → i ≠ 21 → u[i] = v[i] := by
  have within : ∀ i, i < 48 →
      ctxAddr.toNat ≤ (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * i)).toNat ∧
      (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * i)).toNat + 8 ≤ ctxAddr.toNat + ctxSize := by decide +kernel
  have rd := mem.ctxRW.1.sub (within sc hs).1 (within sc hs).2
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[12] = _ at cls
  change Value.get 64 v[14] = _ at index
  unfold word at request
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b133_eval]
  simp only [ctx, cls, index, Ntf.usage_addr sc hs, rd, request, count_classes_rip,
    mediumBranch sc hs, decide_eq_true_eq, ↓reduceIte]
  split <;> rename_i branch
  all_goals
    try simp only [branch, ↓reduceIte]
    refine ⟨?_, ?step, ?usage, ?req, ?classes, ?kept⟩
    case step => alloc_slot_jump
    case usage => rfl
    case req => rfl
    case classes => rfl
    case kept => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
