import ProvableZdr.Mallocng.AllocSlot.ActivatedSlot
import ProvableZdr.Mallocng.AllocSlot.Stack
import ProvableZdr.Mallocng.AllocSlot.Epilogue

/-! Preservation of the saved caller frame across group activation and selection. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word Call ExecWithin NumDisjoint AllInjective KeptBytes savedControls)
open ProvableZdr.Llama2c.StackWords

private theorem bounce_stack_apart {c H} (stack : SlotStack c H) (sc : Nat) (cls : sc < 48) (i : Fin 7) :
    NumDisjoint (ctxAddr + BitVec.ofNat 64 (bounceOffset sc), 1) (slot c i, 8) := by
  have low : 8 ≤ bounceOffset sc := by unfold bounceOffset; omega
  have high : bounceOffset sc + 1 ≤ ctxSize := by unfold bounceOffset ctxSize; omega
  have addr : (ctxAddr + BitVec.ofNat 64 (bounceOffset sc)).toNat = ctxAddr.toNat + bounceOffset sc :=
    toNat_add_small (by rw [ctxAddr_toNat]; unfold ctxSize at high; omega)
  apply stack.ctxInterior _ (by rw [addr]; omega) i
  exact ⟨by dsimp only; rw [addr]; omega, by dsimp only; rw [addr]; omega⟩

theorem activated_saved {E H g c m} (inv : HeapInv E m H) (inj : AllInjective m)
    (member : g ∈ H.metas) (cls : g.sc < 48) (stack : SlotStack c H) (saved : SavedWords c m) :
    SavedWords c (activatedStore m g) := by
  have layout := inv.1.layout
  have addr : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem member)
  obtain ⟨r, hr, _, inside, _⟩ := layout.struct_within addr
  have maskApart (i : Fin 7) (o : Nat) (h : o + 4 ≤ metaBytes) :
      Apart m (slot c i) 8 (g.addr + BitVec.ofNat 64 o) 4 := by
    have sub := struct_sub (layout.struct_low addr) h
    have wr := (HeapInv.struct_writable layout inv.2.1 addr).2.sub sub.1 sub.2
    exact inj.apart (saved.rd i).1 wr.1 (NumDisjoint.within (Within.trans sub inside)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (stack.regions r hr i)).symm
  apply saved.kept (activatedStore_kept m g)
  intro i w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact maskApart i 28 (by decide)
  · exact maskApart i 24 (by decide)
  · have high : bounceOffset g.sc + 1 ≤ ctxSize := by unfold bounceOffset ctxSize; omega
    have low := (inv.2.1.ctxRW.1).1
    have nat := toNat_add_small (a := ctxAddr) (c := bounceOffset g.sc) (by rw [ctxAddr_toNat]; unfold ctxSize at high; omega)
    apply inj.apart (saved.rd i).1 (by rw [nat]; omega) (bounce_stack_apart stack g.sc cls i).symm
  · exact maskApart i 24 (by decide)

/-- The activated slot index reaches the caller with its stack, callee-saves,
control state and direction flag preserved. -/
theorem activated_slot_return {E H g} (entry : ActivationEntry) (c : Call) (v : Regs) (m : KernelData)
    (inv : HeapInv E m H) (inj : AllInjective m) (member : g ∈ H.metas) {rest} (head : H.rings g.sc = g.addr :: rest)
    (codeEq : E.code = code) (ctx : word v 15 = ctxAddr) (owner : entry.owner v = g.addr) (empty : g.avail = 0)
    (ok : g.freed &&& actMask g ≠ 0) (stack : SlotStack c H) (saved : SavedWords c m)
    (sp : word v 4 = c.rsp - 88) (ret : c.Returnable) (ctl : savedControls v = savedControls c.args) :
    let i := (g.freed &&& actMask g).ctz.toNat
    ∃ o, ExecWithin image 224 (entry.thread v m []) o ∧ c.Returns o ∧
      o.store = activatedStore m g ∧ HeapInv E o.store (activatedHeap H g) ∧
      word o.values 0 = BitVec.ofNat 64 i ∧ o.values[22] = v[22] ∧
      i ≤ g.activeIdx ∧ i ≤ g.lastIdx ∧ ∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i := by
  obtain ⟨w, path, post, idx, active, last, unused, sp', df, ctl'⟩ :=
    activated_slot_run entry v m [] inv inj member head codeEq ctx owner empty ok
  have cls : g.sc < 48 := (inv.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
  obtain ⟨o, finish, returns, eq, value, flags⟩ := slot_return c w _ (activated_saved inv inj member cls stack saved)
    (sp'.trans sp) ret (ctl'.trans ctl)
  exact ⟨o, path.exec finish, returns, eq, eq ▸ post, value.trans idx, flags.trans df, active, last, unused⟩

end ProvableZdr.Mallocng.AllocSlot
