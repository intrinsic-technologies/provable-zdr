import ProvableZdr.Mallocng.AllocSlot.Prologue
import ProvableZdr.Mallocng.NtfDequeue
import ProvableZdr.Llama2c.Img.Evals173
import ProvableZdr.Llama2c.Img.Evals174
import ProvableZdr.Llama2c.Img.Evals175

/-! The exhausted class head is unlinked before the next slot or a new group is chosen. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

/-- Dequeue clobbers RAX, RSI, ZF and XMM0; the other live registers pass through. -/
def DequeueKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 6 → i ≠ 19 → i ≠ 23 → w[i] = v[i]

theorem DequeueKeeps.trans {v w z} (h : DequeueKeeps v w) (k : DequeueKeeps w z) :
    DequeueKeeps v z := fun i hi a b c d => (k i hi a b c d).trans (h i hi a b c d)

theorem b2_exhausted (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (ptr : word v 2 = g.addr) (facts : MetaFacts m g) (empty : g.freed = 0) :
    ∃ w, (blk 2 Fn.alloc_slot.b2 v m s).blockStep image = .next (blk 17 Fn.alloc_slot.b17 w m s) ∧
      word w 6 = g.next ∧ DequeueKeeps v w := by
  change Value.get 64 v[2] = _ at ptr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b2_eval]
  simp only [ptr, facts.freed.1, facts.next.1, facts.freed.2, facts.next.2, Ntf.test32_zf,
    empty, decide_true, ↓reduceIte]
  refine ⟨?_, ?step, ?link, ?keep⟩
  case step => alloc_slot_jump
  case link => exact BitVec.setWidth_eq _
  case keep => alloc_slot_regs

theorem b17_links (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (ptr : word v 2 = g.addr) (link : word v 6 = g.next) :
    ∃ w, (blk 17 Fn.alloc_slot.b17 v m s).blockStep image = .next
      (if g.next = g.addr then blk 22 Fn.alloc_slot.b22 w m s else blk 18 Fn.alloc_slot.b18 w m s) ∧
      word w 6 = g.next ∧ DequeueKeeps v w := by
  change Value.get 64 v[2] = _ at ptr
  change Value.get 64 v[6] = _ at link
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b17_eval]
  simp only [ptr, link, cmpSpec_ZF]
  by_cases eq : g.next = g.addr
  · simp only [eq, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?link, ?keep⟩
    case step => alloc_slot_jump
    case link => exact link.trans eq
    case keep => alloc_slot_regs
  · simp only [beq_eq_false_iff_ne.mpr (Ne.symm eq), Bool.false_eq_true, ite_eq_right eq, ↓reduceIte]
    refine ⟨?_, ?step, ?link, ?keep⟩
    case step => alloc_slot_jump
    case link => exact link
    case keep => alloc_slot_regs

/-- The two neighbour writes still read the old head's predecessor, including
when the successor and predecessor are the same group. -/
theorem b18_unlink (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (cls : g.sc < 48) (ctx : word v 15 = ctxAddr) (index : word v 1 = BitVec.ofNat 64 g.sc + 10)
    (ptr : word v 2 = g.addr) (link : word v 6 = g.next) (facts : MetaFacts m g)
    (wrP : Writable image.code m (g.prev + 8) 8)
    (prev : memLoad (memStore m (g.prev + 8) g.next) g.addr 64 = g.prev)
    (wrN : Writable image.code m g.next 8)
    (head : memLoad (memStore (memStore m (g.prev + 8) g.next) g.next g.prev) (activeAddr g.sc) 64 = g.addr)
    (rd : Readable m (activeAddr g.sc) 8) :
    ∃ w, (blk 18 Fn.alloc_slot.b18 v m s).blockStep image = .next
      (blk 21 Fn.alloc_slot.b21 w (memStore (memStore m (g.prev + 8) g.next) g.next g.prev) s) ∧
      DequeueKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[1] = _ at index
  change Value.get 64 v[2] = _ at ptr
  change Value.get 64 v[6] = _ at link
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b18_eval]
  simp only [ctx, index, ptr, link, (active_index _ cls).2, facts.prev.1, facts.prev.2, wrP,
    Readable.memStore facts.prev.1, prev, Writable.memStore wrN, Readable.memStore (Readable.memStore rd _ _),
    head, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?keep⟩
  case step => alloc_slot_jump
  case keep => alloc_slot_regs

theorem b21_advance (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (cls : g.sc < 48) (ctx : word v 15 = ctxAddr) (index : word v 1 = BitVec.ofNat 64 g.sc + 10)
    (ptr : word v 2 = g.addr) (facts : MetaFacts m g) (wr : Writable image.code m (activeAddr g.sc) 8) :
    ∃ w, (blk 21 Fn.alloc_slot.b21 v m s).blockStep image = .next
      (blk 19 Fn.alloc_slot.b19 w (memStore m (activeAddr g.sc) g.next) s) ∧ DequeueKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[1] = _ at index
  change Value.get 64 v[2] = _ at ptr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b21_eval]
  simp only [ctx, index, ptr, (active_index _ cls).2, facts.next.1, facts.next.2, wr, ↓reduceIte]
  refine ⟨?_, ?step, ?keep⟩
  case step => alloc_slot_jump
  case keep => alloc_slot_regs

theorem b22_clearHead (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc : Nat)
    (cls : sc < 48) (ctx : word v 15 = ctxAddr) (index : word v 1 = BitVec.ofNat 64 sc + 10)
    (wr : Writable image.code m (activeAddr sc) 8) :
    ∃ w, (blk 22 Fn.alloc_slot.b22 v m s).blockStep image = .next
      (blk 19 Fn.alloc_slot.b19 w (memStore m (activeAddr sc) (0 : BitVec 64)) s) ∧ DequeueKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[1] = _ at index
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b22_eval]
  simp only [ctx, index, (active_index sc cls).2, wr, ↓reduceIte]
  exact ⟨_, by alloc_slot_jump, by alloc_slot_regs⟩

theorem b19_clearLinks (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (cls : g.sc < 48) (ctx : word v 15 = ctxAddr) (arg : word v 14 = BitVec.ofNat 64 g.sc)
    (ptr : word v 2 = g.addr) (wr : Writable image.code m g.addr 16) (next : BitVec 64)
    (rd : Readable (memStore m g.addr (0 : BitVec 128)) (activeAddr g.sc) 8)
    (loaded : memLoad (memStore m g.addr (0 : BitVec 128)) (activeAddr g.sc) 64 = next) :
    let z := memStore m g.addr (0 : BitVec 128)
    ∃ w, (blk 19 Fn.alloc_slot.b19 v m s).blockStep image = .next
      (if next = 0 then blk 20 Fn.alloc_slot.b20 w z s else blk 4 Fn.alloc_slot.b4 w z s) ∧
      word w 6 = next ∧ DequeueKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[14] = _ at arg
  change Value.get 64 v[2] = _ at ptr
  have addr : ∀ sc : Nat, sc < 48 → ctxAddr + (BitVec.ofNat 64 sc <<< 3) + 80 = activeAddr sc := by decide +kernel
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b19_eval]
  simp only [ctx, arg, ptr, addr _ cls, wr, rd, loaded, X86Proofs.Refine.testFlags_ZF, BitVec.and_self, ↓reduceIte]
  by_cases zero : next = 0
  · simp only [zero, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?next, ?keep⟩
    case step => alloc_slot_jump
    case next => exact BitVec.setWidth_eq _
    case keep => alloc_slot_regs
  · simp only [beq_eq_false_iff_ne.mpr zero, Bool.not_false, ite_eq_right zero, ↓reduceIte]
    refine ⟨?_, ?step, ?next, ?keep⟩
    case step => alloc_slot_jump
    case next => exact BitVec.setWidth_eq _
    case keep => alloc_slot_regs

theorem b20_newGroup (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 20 Fn.alloc_slot.b20 v m s).blockStep image = .next (blk 131 Fn.alloc_slot.b131 w m s) ∧
      DequeueKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b20_eval]
  refine ⟨?_, ?step, ?keep⟩
  case step => alloc_slot_jump
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
