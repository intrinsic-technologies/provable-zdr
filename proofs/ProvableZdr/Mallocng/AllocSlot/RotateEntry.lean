import ProvableZdr.Mallocng.AllocSlot.RotateWF
import ProvableZdr.Mallocng.AllocSlot.TryFrame

/-! Execution from the normal alloc_slot entry to the rotated head in block 4. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word Call ExecWithin KeptBytes AllInjective savedControls)
open ProvableZdr.Llama2c.StackWords

theorem successor_head {E H g rest} (wf : HeapWF E H) (member : g ∈ H.metas)
    (ring : H.rings g.sc = g.addr :: rest) : g.next = (rest ++ [g.addr]).headD 0 := by
  obtain ⟨x, hx, atZero, _, next⟩ := wf.ringLinked g.sc 0 (by simp [ring])
  have same : x = g := wf.layout.meta_unique member hx (by simpa [ring] using atZero)
  subst x
  cases rest with
  | nil => simpa [ring] using next
  | cons b tl =>
    have ix : 1 < (g.addr :: b :: tl).length := by simp
    simpa [ring, Nat.mod_eq_of_lt ix, List.getD_eq_getElem?_getD] using next

/-- An empty available mask and a nonempty freed mask at the old head cause one
rotation of the ring. The new state and the caller's saved frame both hold. -/
theorem rotate_prefix {E H g rest} (c : Call) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (member : g ∈ H.metas) (head : H.rings g.sc = g.addr :: rest) (arg : word c.args 7 = BitVec.ofNat 64 g.sc)
    (codeEq : E.code = code) (empty : g.avail = 0) (freed : g.freed ≠ 0) (stack : SlotStack c H) :
    let r := rest ++ [g.addr]
    let z := memStore (saved c) (activeAddr g.sc) (r.headD 0)
    ∃ e, StepsLe image 62 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) (blk 4 Fn.alloc_slot.b4 e z []) ∧
      HeapInv E z (H.setRing g.sc r) ∧ AllInjective z ∧ SavedWords c z ∧ word e 6 = r.headD 0 ∧ word e 14 = BitVec.ofNat 64 g.sc ∧ word e 15 = ctxAddr ∧
      word e 4 = c.rsp - 88 ∧ savedControls e = savedControls c.args ∧ e[22] = c.args[22] := by
  have cls := (inv.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
  have headPtr : H.active g.sc = g.addr := by simp [HeapState.active, head]
  have memberAddr : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem member)
  have nz : H.active g.sc ≠ 0 := headPtr ▸ inv.1.layout.meta_ne_zero memberAddr
  obtain ⟨a, entry, entered⟩ := b0_step c [] g.sc cls arg inv.2.1 inj stack.room stack.depth stack.align stack.ctx
  rw [ite_eq_right nz] at entry
  have ptr := entered.head.trans headPtr
  have savedMem := stack.savedMem inv.1.layout inv.2.1 inj
  have save := save_kept c (spills c) c.mem
  have savedInv : HeapInv E (saved c) H := ⟨inv.1, savedMem, inv.2.2.of_kept save⟩
  have savedInj := AllInjective.of_space save.space inj
  have facts : MetaFacts (saved c) g := MetaFacts.of_fields fun f hf => savedMem.fields f (HeapState.mem_fields_meta member hf)
  have next := successor_head inv.1 member head
  obtain ⟨b, step1, ix1, ptr1, kb⟩ := b1_empty a (saved c) [] g ptr facts empty
  obtain ⟨d, step2, ix2, ptr2, kd⟩ := b2_freed b (saved c) [] g ptr1 facts freed
  have k2 := kb.trans kd
  have ctxD : word d 15 = ctxAddr := k2.ctx.trans entered.ctx
  have inside := activeAddr_within cls
  have wr := savedMem.ctxRW.2.sub inside.1 inside.2
  rw [codeEq] at wr
  obtain ⟨e, step3, ptr3, ke⟩ := b3_head d (saved c) [] g.sc cls ctxD (ix2.trans (ix1.trans entered.index)) wr
  let r := rest ++ [g.addr]
  have gd : word d 6 = r.headD 0 := ptr2.trans next
  rw [gd] at step3
  let z := memStore (saved c) (activeAddr g.sc) (r.headD 0)
  have post : HeapInv E z (H.setRing g.sc r) := rotate_inv savedInv savedInj member head empty freed
  have inj' : AllInjective z := AllInjective.of_space (KeptBytes.store (saved c) (activeAddr g.sc) (r.headD 0)).space savedInj
  have keep := k2.trans ke
  refine ⟨e, ?_, post, inj', sameHead_saved savedInv savedInj g.sc cls (r.headD 0) stack (SavedWords.prologue c stack.room),
    ptr3.trans gd, keep.cls.trans entered.class14,
    keep.ctx.trans entered.ctx,
    keep.rsp.trans entered.rsp, ?_,
    keep.df.trans (by apply entered.kept <;> decide)⟩
  · exact (((StepsLe.blockAt (n := 30) func_alloc_slot entry (by decide)).trans
      (StepsLe.blockAt (n := 8) func_alloc_slot step1 (by decide))).trans
      (StepsLe.blockAt (n := 16) func_alloc_slot step2 (by decide))).trans
      (StepsLe.blockAt (n := 8) func_alloc_slot step3 (by decide))
  · apply keep.controls.trans
    unfold savedControls; rw [entered.kept, entered.kept] <;> decide

end ProvableZdr.Mallocng.AllocSlot
