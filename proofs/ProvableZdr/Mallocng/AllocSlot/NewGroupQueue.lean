import ProvableZdr.Mallocng.AllocSlot.Epilogue
import ProvableZdr.Mallocng.MemOps
import ProvableZdr.Llama2c.Img.Evals183
import ProvableZdr.Llama2c.Img.Evals184
import ProvableZdr.Llama2c.Img.Evals192

/-! Publishing a newly initialized group as the sole member of its class ring. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe ExecWithin AllInjective savedControls KeptBytes)

/-- The queue sequence changes RAX, R14, ZF and XMM2. -/
def QueueKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 14 → i ≠ 19 → i ≠ 25 → w[i] = v[i]

theorem QueueKeeps.trans {v w z} (h : QueueKeeps v w) (k : QueueKeeps w z) : QueueKeeps v z :=
  fun i hi a b c d => (k i hi a b c d).trans (h i hi a b c d)

theorem QueueKeeps.word {v w} (h : QueueKeeps v w) (i : Nat) (hi : i < Reg.count := by decide)
    (a : i ≠ 0 := by decide) (b : i ≠ 14 := by decide) (c : i ≠ 19 := by decide)
    (d : i ≠ 25 := by decide) : word w i hi = word v i hi :=
  congrArg (Value.get 64) (h i hi a b c d)

private theorem b73_unlinked (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (rd : Readable m (word v 5) 8) (zero : memLoad m (word v 5) 64 = 0) :
    ∃ w, (blk 73 Fn.alloc_slot.b73 v m s).blockStep image = .next (blk 75 Fn.alloc_slot.b75 w m s) ∧
      word w 14 = word v 14 ∧ QueueKeeps v w := by
  simp only [word] at rd zero
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b73_eval]
  simp only [rd, zero, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?word, ?keep⟩
  case step => alloc_slot_jump
  case word => rfl
  case keep => alloc_slot_regs

private theorem b75_empty (v : Regs) (m : KernelData) (s : List (Frame KernelData)) {sc : Nat}
    (cls : sc < 48) (ctx : word v 15 = ctxAddr) (arg : word v 14 = BitVec.ofNat 64 sc)
    (rd : Readable m (activeAddr sc) 8) (zero : memLoad m (activeAddr sc) 64 = 0) :
    ∃ w, (blk 75 Fn.alloc_slot.b75 v m s).blockStep image = .next (blk 130 Fn.alloc_slot.b130 w m s) ∧
      word w 14 = BitVec.ofNat 64 sc + 10 ∧ QueueKeeps v w := by
  simp only [word] at ctx arg
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b75_eval]
  simp only [ctx, arg, (active_index _ cls).2, rd, zero, X86Proofs.Refine.testFlags_ZF,
    BitVec.and_self, beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?word, ?keep⟩
  case step => alloc_slot_jump
  case word => exact BitVec.setWidth_eq _
  case keep => alloc_slot_regs

/-- The aligned frame spill from block 132 supplies both self-links. The code
writes them with one MOVUPS before publishing the new class head. -/
private theorem b130_publish (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (cls : g.sc < 48) (ctx : word v 15 = ctxAddr) (arg : word v 14 = BitVec.ofNat 64 g.sc + 10)
    (ptr : word v 5 = g.addr) (rd : Readable m (word v 4) 16) (aligned : (word v 4).toNat % 16 = 0)
    (spill : memLoad m (word v 4) 128 = pairOf g.addr)
    (links : Writable image.code m g.addr 16) (head : Writable image.code m (activeAddr g.sc) 8) :
    let z := memStore (memStore m g.addr (pairOf g.addr)) (activeAddr g.sc) g.addr
    ∃ w, (blk 130 Fn.alloc_slot.b130 v m s).blockStep image = .next (blk 77 Fn.alloc_slot.b77 w z s) ∧
      QueueKeeps v w := by
  simp only [word] at ctx arg ptr rd aligned spill
  dsimp only
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b130_eval]
  simp only [ctx, arg, ptr, (active_index _ cls).2, rd, aligned, spill, links, head.memStore,
    and_self, ↓reduceIte]
  exact ⟨_, by alloc_slot_jump, by alloc_slot_regs⟩

private theorem b77_zero (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 77 Fn.alloc_slot.b77 v m s).blockStep image = .next (blk 33 Fn.alloc_slot.b33 w m s) ∧
      word w 0 = 0 ∧ QueueKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b77_eval]
  refine ⟨?_, ?step, ?word, ?keep⟩
  case step => alloc_slot_jump
  case word => rfl
  case keep => alloc_slot_regs

/-- Queue the initialized group, with slot zero already removed from its mask.
The intermediate heap only needs a layout: publication restores the ring links
in memory before the caller establishes the new well-formed heap. -/
theorem newGroup_queue {E H m g} (v : Regs) (s : List (Frame KernelData))
    (layout : HeapLayout E H) (mem : HeapMem E m H) (inj : AllInjective m) (hg : g ∈ H.metas)
    (cls : g.sc < 48) (empty : H.rings g.sc = []) (unlinked : g.prev = 0)
    (ptr : word v 5 = g.addr) (ctx : word v 15 = ctxAddr) (arg : word v 14 = BitVec.ofNat 64 g.sc)
    (rd : Readable m (word v 4) 16) (aligned : (word v 4).toNat % 16 = 0)
    (spill : memLoad m (word v 4) 128 = pairOf g.addr) (codeEq : E.code = image.code) :
    let z := memStore (memStore m g.addr (pairOf g.addr)) (activeAddr g.sc) g.addr
    ∃ w, StepsLe image 32 (blk 73 Fn.alloc_slot.b73 v m s) (blk 33 Fn.alloc_slot.b33 w z s) ∧
      word w 0 = 0 ∧ QueueKeeps v w ∧ HeapMem E z (queueState H g) := by
  have f := MetaFacts.of_fields fun field hf => mem.fields field (HeapState.mem_fields_meta hg hf)
  have head := active_fact mem cls
  have null : H.active g.sc = 0 := by simp [HeapState.active, empty]
  obtain ⟨a, aStep, scA, keepA⟩ := b73_unlinked v m s (ptr ▸ f.prev.1) (ptr ▸ f.prev.2.trans unlinked)
  obtain ⟨b, bStep, scB, keepB⟩ := b75_empty a m s cls ((keepA.word 15).trans ctx)
    (scA.trans arg) head.1 (head.2.trans null)
  have keep := keepA.trans keepB
  have sp := keep.word 4
  have room := (HeapInv.struct_writable layout mem (List.mem_append_left _ (List.mem_map_of_mem hg))).2
  have linkW : Writable E.code m g.addr 16 := room.sub (Nat.le_refl _) (by unfold metaBytes; omega)
  have headW := mem.ctxRW.2.sub (activeAddr_within cls).1 (activeAddr_within cls).2
  rw [codeEq] at linkW headW
  obtain ⟨d, dStep, keepD⟩ := b130_publish b m s g cls ((keep.word 15).trans ctx) scB
    ((keep.word 5).trans ptr) (sp ▸ rd) (sp ▸ aligned) (sp ▸ spill) linkW headW
  obtain ⟨w, last, zero, keepW⟩ := b77_zero d _ s
  exact ⟨w, ((((StepsLe.blockAt (n := 4) func_alloc_slot aStep (by decide)).trans
    (StepsLe.blockAt (n := 8) func_alloc_slot bStep (by decide))).trans
    (StepsLe.blockAt (n := 12) func_alloc_slot dStep (by decide))).trans
    (StepsLe.blockAt (n := 8) func_alloc_slot last (by decide))), zero, (keep.trans keepD).trans keepW,
    mem.queueEmpty layout inj hg cls empty⟩

end ProvableZdr.Mallocng.AllocSlot
