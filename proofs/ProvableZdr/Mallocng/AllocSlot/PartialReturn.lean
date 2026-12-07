import ProvableZdr.Mallocng.AllocSlot.ActivatedReturn

/-! A partially active singleton expands its group, activates a freed slot and
returns its index through the normal epilogue. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call ExecWithin NumDisjoint AllInjective KeptBytes savedControls)
open ProvableZdr.Llama2c.StackWords

private theorem expanded_saved {E H g c m} (inv : HeapInv E m H) (inj : AllInjective m)
    (member : g ∈ H.metas) (stack : SlotStack c H) (saved : SavedWords c m) (b : BitVec 8) :
    SavedWords c (memStore m (g.group + 8) b) := by
  let f := indexField g g.activeByte
  have zone : f ∈ H.groupZoneFields := List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨g, member, by simp [f, indexField, HeapState.groupFieldsOf]⟩))
  obtain ⟨r, hr, ⟨owner, kind⟩, lo, high⟩ := inv.1.groupZone f zone
  have rd := (inv.2.1.rw r hr (by rw [kind]; rfl)).1
  have readable : Readable m (g.group + 8) 1 := rd.sub lo high
  apply saved.kept (KeptBytes.store m (g.group + 8) b)
  intro i w hw
  obtain rfl := List.mem_singleton.mp hw
  exact inj.apart (saved.rd i).1 readable.1 (NumDisjoint.within (show Within f.range r.range from ⟨lo, high⟩)
    ⟨Nat.le_refl _, Nat.le_refl _⟩ (stack.regions r hr i)).symm

/-- From the singleton expansion at block 25 to the caller. RAX is an active,
unoccupied slot index in the enlarged group. The concrete writes and their abstract
heap state are determined by the boundary iteration count. -/
theorem partial_slot_return {E H g} (c : Call) (v : Regs) (m : KernelData)
    (inv : HeapInv E m H) (inj : AllInjective m) (member : g ∈ H.metas) (head : H.rings g.sc = [g.addr])
    (codeEq : E.code = code) (ctx : word v 15 = ctxAddr) (owner : word v 10 = g.addr)
    (group : word v 8 = g.group) (index : word v 9 = BitVec.ofNat 64 g.activeIdx)
    (empty : g.avail = 0) (partialIdx : g.activeIdx < g.lastIdx)
    (stack : SlotStack c H) (saved : SavedWords c m) (sp : word v 4 = c.rsp - 88)
    (ret : c.Returnable) (ctl : savedControls v = savedControls c.args) :
    ∃ o j, j ≤ 168 ∧
      (let b := expandedByte g (g.activeIdx + 2 + j)
       let y := {g with activeByte := b}
       let i := (g.freed &&& actMask y).ctz.toNat
       ExecWithin image 4344 (blk 25 Fn.alloc_slot.b25 v m []) o ∧ c.Returns o ∧
         o.store = activatedStore (memStore m (g.group + 8) b) y ∧
         HeapInv E o.store (activatedHeap (activeState H g b) y) ∧
         word o.values 0 = BitVec.ofNat 64 i ∧ o.values[22] = v[22] ∧
         i ≤ y.activeIdx ∧ i ≤ g.lastIdx ∧ ∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i) := by
  have cls : g.sc < 48 := (inv.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
  obtain ⟨a, j, bound, growth, inv', inj', hy, nonzero, _, owner', kept⟩ :=
    partial_group_inv v m [] inv inj member cls codeEq partialIdx owner group index
  let b := expandedByte g (g.activeIdx + 2 + j)
  let y := {g with activeByte := b}
  let Y := activeState H g b
  have nextStack : SlotStack c Y :=
    ⟨stack.room, stack.depth, stack.align, stack.ctx, stack.regions, stack.statics⟩
  have same (i : Nat) (hi : i = 4 ∨ i = 15 ∨ i = 22 ∨ i = 39 ∨ i = 53) :
      a[i]'(by rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide) =
        v[i]'(by rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide) := by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> apply kept <;> decide
  have nextCtl : savedControls a = savedControls c.args := by
    rw [← ctl]; unfold savedControls; rw [same 53 (by decide), same 39 (by decide)]
  obtain ⟨o, suffix, returns, eq, post, result, df, active, last, free⟩ := activated_slot_return .r10 c a _
    inv' inj' hy (rest := []) head codeEq ((congrArg (Value.get 64) (same 15 (by decide))).trans ctx) owner'
    empty nonzero nextStack (expanded_saved inv inj member stack saved b)
    ((congrArg (Value.get 64) (same 4 (by decide))).trans sp) ret nextCtl
  exact ⟨o, j, bound, growth.exec suffix, returns, eq, post, result, df.trans (same 22 (by decide)), active, last, free⟩

end ProvableZdr.Mallocng.AllocSlot
