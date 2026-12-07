import ProvableZdr.Mallocng.AllocSlot.Select
import ProvableZdr.Mallocng.AllocSlot.Epilogue
import ProvableZdr.Mallocng.AllocSlot.Stack

/-! The execution from `alloc_slot` entry to return when the head group has an
available slot. The returned index is the trailing-zero count of the old mask. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call Range KeptBytes NumDisjoint AllInjective savedControls ExecWithin)
open ProvableZdr.Llama2c.StackWords

/-- End-to-end execution of the available-head path, with the entry frame restored,
the selected bit removed from the head meta in memory, and the direction flag preserved. -/
theorem available_run {E H} (c : Call) (sc : Nat) (hsc : sc < 48) (arg : word c.args 7 = BitVec.ofNat 64 sc)
    (codeEq : E.code = image.code) (inv : HeapInv E c.mem H)
    (inj : AllInjective c.mem) (stack : SlotStack c H) (ret : c.Returnable)
    (g : Meta) (hg : g ∈ H.metas) (head : H.active sc = g.addr) (nz : g.avail ≠ 0) :
    let i := g.avail.ctz.toNat
    let mask := g.avail - BitVec.twoPow 32 i
    ∃ o, ExecWithin image 70 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) o ∧ c.Returns o ∧
      word o.values 0 = BitVec.ofNat 64 i ∧ o.values[22] = c.args[22] ∧
      o.store = memStore (saved c) (g.addr + 24) mask ∧ HeapInv E o.store (H.updMetas (setAvail g.addr mask)) := by
  have layout := inv.1.layout
  have mem := inv.2.1
  let idx := g.avail.ctz.toNat
  let mask := g.avail - BitVec.twoPow 32 idx
  let m' := memStore (saved c) (g.addr + 24) mask
  have member : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hg)
  have nonnull : H.active sc ≠ 0 := head ▸ layout.meta_ne_zero member
  obtain ⟨u, s0, entered⟩ := b0_step c [] sc hsc arg mem inj stack.room stack.depth stack.align stack.ctx
  rw [ite_eq_right nonnull] at s0
  have ptr : word u 2 = g.addr := entered.head.trans head
  have mem₁ := stack.savedMem layout mem inj
  have kept := save_kept c (spills c) c.mem
  have inj₁ := AllInjective.of_space kept.space inj
  have mf := MetaFacts.of_fields (fun f hf => mem₁.fields f (HeapState.mem_fields_meta hg hf))
  obtain ⟨v, s1, av, k1⟩ := b1_avail u (saved c) [] g.avail (ptr ▸ mf.avail.1) (ptr ▸ mf.avail.2) nz
  have ptr' : word v 2 = g.addr := (congrArg (Value.get 64) (k1 2 (by decide) (by decide) (by decide))).trans ptr
  have sub : Within (g.addr + 24, 4) (g.addr, metaBytes) := struct_sub (layout.struct_low member) (by decide)
  have wr := (HeapInv.struct_writable layout mem₁ member).2.sub sub.1 sub.2
  rw [codeEq] at wr
  have savedInv : HeapInv E (saved c) H := ⟨inv.1, mem₁, inv.2.2.of_kept kept⟩
  obtain ⟨z, selection, post, result, ks⟩ := select_run v (saved c) [] savedInv inj₁ hg codeEq ptr'
    (by rw [av]; exact setWidth_32 _) nz
  have held (j : Nat) (hj : j < Reg.count) (h0 : j ≠ 0) (h1 : j ≠ 1) (h2 : j ≠ 2) (h19 : j ≠ 19) :
      z[j] = u[j] := (ks j hj h0 h1 h2 h19).trans (k1 j hj h0 h19)
  have sp : word z 4 = c.rsp - 88 :=
    (congrArg (Value.get 64) (held 4 (by decide) (by decide) (by decide) (by decide) (by decide))).trans entered.rsp
  have ctrl (j : Nat) (hj : j = 22 ∨ j = 39 ∨ j = 53) : z[j]'(by rcases hj with rfl | rfl | rfl <;> decide) =
      c.args[j]'(by rcases hj with rfl | rfl | rfl <;> decide) := by
    rcases hj with rfl | rfl | rfl <;> rw [held, entered.kept] <;> decide
  have ctl : savedControls z = savedControls c.args := by
    unfold savedControls; rw [ctrl 53 (by decide), ctrl 39 (by decide)]
  have frame : SavedWords c m' := by
    refine (SavedWords.prologue c stack.room).kept (KeptBytes.store (saved c) (g.addr + 24) mask) ?_
    intro i a ha
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨r, hr, _, inside, _⟩ := layout.struct_within member
    apply inj₁.apart (stack.room.read i).1 wr.1
    apply NumDisjoint.symm
    exact NumDisjoint.within (Within.trans sub inside)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (stack.regions r hr i)
  obtain ⟨o, endPath, returns, store, rax, df⟩ := slot_return c z m' frame sp ret ctl
  refine ⟨o, ?_, returns, rax.trans result, df.trans (ctrl 22 (by decide)), store, store ▸ post⟩
  exact (ExecWithin.next func_alloc_slot s0 (ExecWithin.next func_alloc_slot s1
    (selection.exec endPath))).mono (by dsimp only [blk]; decide)

end ProvableZdr.Mallocng.AllocSlot
