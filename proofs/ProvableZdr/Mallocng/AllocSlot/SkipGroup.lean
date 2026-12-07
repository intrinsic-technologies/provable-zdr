import ProvableZdr.Mallocng.AllocSlot.TryHead
import ProvableZdr.Llama2c.Img.Evals175

/-! A completely freed, freeable candidate advances the ring head again before
the activity test. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

theorem b23_skip (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (packed : word v 1 = (g.word.setWidth 8).setWidth 64) (freeable : g.freeable = true) :
    ∃ w, (blk 23 Fn.alloc_slot.b23 v m s).blockStep image = .next (blk 24 Fn.alloc_slot.b24 w m s) ∧
      word w 6 = word v 6 ∧ TryKeeps v w := by
  change Value.get 64 v[1] = _ at packed
  have free := beq_iff_eq.mp freeable
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b23_eval]
  simp only [packed, Ntf.s8_64_32, Ntf.freeable_zf free, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?ptr, ?keep⟩
  case step => alloc_slot_jump
  case ptr => rfl
  case keep => alloc_slot_regs

theorem b24_next (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g next : Meta)
    (sc : Nat) (cls : sc < 48) (ctx : word v 15 = ctxAddr) (index : word v 14 = BitVec.ofNat 64 sc)
    (ptr : word v 6 = g.addr) (linked : g.next = next.addr) (facts : MetaFacts m g)
    (write : Writable image.code m (activeAddr sc) 8)
    (afterStore : MetaFacts (memStore m (activeAddr sc) next.addr) next) :
    ∃ w, (blk 24 Fn.alloc_slot.b24 v m s).blockStep image = .next
      (blk 5 Fn.alloc_slot.b5 w (memStore m (activeAddr sc) next.addr) s) ∧
      word w 6 = next.addr ∧ word w 2 = next.freed.setWidth 64 ∧ TryKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[14] = _ at index
  change Value.get 64 v[6] = _ at ptr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b24_eval]
  simp only [ptr, ctx, index, Ntf.activeAddr_b5 cls, write, facts.next.1, facts.next.2, linked,
    afterStore.freed.1, afterStore.freed.2, ↓reduceIte]
  refine ⟨?_, ?step, ?owner, ?bits, ?keep⟩
  case step => alloc_slot_jump
  case owner => exact BitVec.setWidth_eq _
  case bits => exact BitVec.setWidth_eq _
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
