import ProvableZdr.Mallocng.AllocSlot.DequeueEntry

/-! The two ways to enter group allocation agree on the empty ring and the saved caller. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe AllInjective savedControls)
open ProvableZdr.Llama2c.StackWords

/-- Exactly the entry states which reach block 131: the class is already
empty or its only remaining member has exhausted both masks. -/
inductive NeedsGroup (H : HeapState) (sc : Nat) : Option Meta → Prop
  | empty (ring : H.rings sc = []) : NeedsGroup H sc none
  | exhausted (g : Meta) (hg : g ∈ H.metas) (classEq : g.sc = sc)
    (ring : H.rings sc = [g.addr]) (avail : g.avail = 0) (freed : g.freed = 0) :
    NeedsGroup H sc (some g)

/-- The push sequence is the same in both branches. Dequeueing also clears the
old head's links and the context pointer, preserving its live slots. -/
theorem newGroup_entry {E H old} (c : Call) (s : List (Frame KernelData)) (sc : Nat)
    (cls : sc < 48) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (enter : NeedsGroup H sc old) (arg : word c.args 7 = BitVec.ofNat 64 sc)
    (codeEq : E.code = code) (stack : SlotStack c H) :
    let X := old.elim H (dequeueState H)
    let z := old.elim (saved c) (dequeuedStore (saved c))
    ∃ u, StepsLe image 120 (blk 0 Fn.alloc_slot.b0 c.args c.mem s) (blk 131 Fn.alloc_slot.b131 u z s) ∧
      X.rings sc = [] ∧ DequeuedRegs c sc u ∧ HeapInv E z X ∧ AllInjective z ∧ SavedWords c z := by
  cases enter with
  | empty ring =>
    dsimp only [Option.elim]
    have zero : H.active sc = 0 := by simp [HeapState.active, ring]
    obtain ⟨u, path, regs⟩ := b0_step c s sc cls arg inv.2.1 inj stack.room stack.depth stack.align stack.ctx
    rw [ite_eq_left zero] at path
    have kept := save_kept c (spills c) c.mem
    have valid : HeapInv E (saved c) H :=
      ⟨inv.1, stack.savedMem inv.1.layout inv.2.1 inj, inv.2.2.of_kept kept⟩
    have timed : StepsLe image 120 (blk 0 Fn.alloc_slot.b0 c.args c.mem s) (blk 131 Fn.alloc_slot.b131 u (saved c) s) :=
      StepsLe.blockAt func_alloc_slot path (by decide)
    refine ⟨u, timed, ring, ?_, valid,
      AllInjective.of_space kept.space inj, SavedWords.prologue c stack.room⟩
    refine ⟨regs.request, regs.class12, regs.class14, regs.ctx, regs.rsp, ?_, ?_⟩
    · unfold savedControls; rw [regs.kept 53, regs.kept 39] <;> decide
    · apply regs.kept <;> decide
  | exhausted g hg classEq ring avail freed =>
    subst sc
    obtain ⟨u, path, _, regs, post, inj', frame⟩ :=
      exhausted_entry c s inv inj hg ring arg codeEq avail freed stack
    exact ⟨u, path, by simp [dequeueState, HeapState.setRing, HeapState.updMetas, ring], regs, post, inj', frame⟩

end ProvableZdr.Mallocng.AllocSlot
