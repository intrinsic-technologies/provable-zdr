import ProvableZdr.Mallocng.AllocSlot.RotateEntry
import ProvableZdr.Mallocng.AllocSlot.SkipGroup

/-! Entry-to-return allocation in a singleton class ring with freed slots. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word Call ExecWithin KeptBytes AllInjective savedControls)
open ProvableZdr.Llama2c.StackWords

/-- On a singleton the head rotation stores the same meta address. The heap,
caller frame and prologue registers are ready for the candidate tests at block 4. -/
theorem singleton_prefix {E H g} (c : Call) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (member : g ∈ H.metas) (head : H.rings g.sc = [g.addr]) (arg : word c.args 7 = BitVec.ofNat 64 g.sc)
    (codeEq : E.code = code) (empty : g.avail = 0) (freed : g.freed ≠ 0) (stack : SlotStack c H) :
    let z := memStore (saved c) (activeAddr g.sc) g.addr
    ∃ e, StepsLe image 62 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) (blk 4 Fn.alloc_slot.b4 e z []) ∧
      HeapInv E z H ∧ AllInjective z ∧ SavedWords c z ∧ word e 6 = g.addr ∧ word e 14 = BitVec.ofNat 64 g.sc ∧ word e 15 = ctxAddr ∧
      word e 4 = c.rsp - 88 ∧ savedControls e = savedControls c.args ∧ e[22] = c.args[22] := by
  have same : H.setRing g.sc [g.addr] = H := by
    unfold HeapState.setRing
    have eq : (fun i => if i = g.sc then [g.addr] else H.rings i) = H.rings := by
      funext i; by_cases h : i = g.sc <;> simp [h, head]
    rw [eq]
  simpa only [List.nil_append, List.headD_cons, same] using
    (rotate_prefix c inv inj member head arg codeEq empty freed stack)

/-- The candidate test at block 4 also serves a singleton left after dequeue.
A completely freed singleton skips to itself and writes its own class head. -/
theorem singleton_mask_test {E H g} (c : Call) (e : Regs) (z : KernelData)
    (post : HeapInv E z H) (inj' : AllInjective z) (member : g ∈ H.metas)
    (head : H.rings g.sc = [g.addr]) (codeEq : E.code = code) (stack : SlotStack c H)
    (frame : SavedWords c z) (ptr : word e 6 = g.addr) (ix : word e 14 = BitVec.ofNat 64 g.sc)
    (ctx : word e 15 = ctxAddr) (sp : word e 4 = c.rsp - 88) (ctl : savedControls e = savedControls c.args) :
    let z' := if g.freed = allMask32 g then memStore z (activeAddr g.sc) g.addr else z
    ∃ w, StepsLe image 44 (blk 4 Fn.alloc_slot.b4 e z []) (blk 5 Fn.alloc_slot.b5 w z' []) ∧
      HeapInv E z' H ∧ AllInjective z' ∧ SavedWords c z' ∧ word w 6 = g.addr ∧ word w 2 = g.freed.setWidth 64 ∧
      word w 15 = ctxAddr ∧ word w 4 = c.rsp - 88 ∧ savedControls w = savedControls c.args ∧ w[22] = e[22] := by
  have cls := (post.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
  have facts : MetaFacts z g := MetaFacts.of_fields fun f hf => post.2.1.fields f (HeapState.mem_fields_meta member hf)
  obtain ⟨w, step4, owner, bits, packed, kw⟩ := b4_mask e z [] g ptr facts
  have regs {v} (keep : TryKeeps e v) :
      word v 15 = ctxAddr ∧ word v 4 = c.rsp - 88 ∧ savedControls v = savedControls c.args ∧ v[22] = e[22] :=
    ⟨keep.ctx.trans ctx, keep.rsp.trans sp, keep.controls.trans ctl, keep.df⟩
  dsimp only
  by_cases full : g.freed = allMask32 g
  · rw [ite_eq_left full] at step4 ⊢
    obtain ⟨x, step23, ptrX, kx⟩ := b23_skip w z [] g packed (post.1.metaOk g member).2.2.1
    have keep := kw.trans kx
    have ixX : word x 14 = BitVec.ofNat 64 g.sc :=
      keep.cls.trans ix
    have nextInv := sameHead_inv post inj' head
    have facts' : MetaFacts (memStore z (activeAddr g.sc) g.addr) g :=
      MetaFacts.of_fields fun f hf => nextInv.2.1.fields f (HeapState.mem_fields_meta member hf)
    have room := activeAddr_within cls
    have write := post.2.1.ctxRW.2.sub room.1 room.2
    rw [codeEq] at write
    obtain ⟨u, step24, owner', bits', ku⟩ := b24_next x z [] g g g.sc cls (regs keep).1 ixX
      (ptrX.trans owner) (singleton_next post.1 member head) facts write facts'
    refine ⟨u, ?_, nextInv, AllInjective.of_space (KeptBytes.store z (activeAddr g.sc) g.addr).space inj',
      sameHead_saved post inj' g.sc cls g.addr stack frame, owner', bits', regs (keep.trans ku)⟩
    exact (((StepsLe.blockAt (n := 20) func_alloc_slot step4 (by decide)).trans
      (StepsLe.blockAt (n := 8) func_alloc_slot step23 (by decide))).trans
      (StepsLe.blockAt (n := 16) func_alloc_slot step24 (by decide)))
  · rw [ite_eq_right full] at step4 ⊢
    exact ⟨w, (StepsLe.blockAt (n := 20) func_alloc_slot step4 (by decide)).mono (by decide),
      post, inj', frame, owner, bits, regs kw⟩

/-- The candidate comes from block 4 directly, or through blocks 23 and 24
when the completely freed group is skipped. A singleton's successor is itself. -/
theorem singleton_candidate {E H g} (c : Call) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (member : g ∈ H.metas) (head : H.rings g.sc = [g.addr]) (arg : word c.args 7 = BitVec.ofNat 64 g.sc)
    (codeEq : E.code = code) (empty : g.avail = 0) (freed : g.freed ≠ 0) (stack : SlotStack c H) :
    let z := memStore (saved c) (activeAddr g.sc) g.addr
    let z' := if g.freed = allMask32 g then memStore z (activeAddr g.sc) g.addr else z
    ∃ w, StepsLe image 106 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) (blk 5 Fn.alloc_slot.b5 w z' []) ∧
      HeapInv E z' H ∧ AllInjective z' ∧ SavedWords c z' ∧ word w 6 = g.addr ∧ word w 2 = g.freed.setWidth 64 ∧
      word w 15 = ctxAddr ∧ word w 4 = c.rsp - 88 ∧ savedControls w = savedControls c.args ∧ w[22] = c.args[22] := by
  let z := memStore (saved c) (activeAddr g.sc) g.addr
  obtain ⟨e, route, post, inj', frame, ptr, ix, ctx, sp, ctl, df⟩ :=
    singleton_prefix c inv inj member head arg codeEq empty freed stack
  obtain ⟨w, test, inv', inject, saved', owner, bits, context, base, controls, dir⟩ :=
    singleton_mask_test c e z post inj' member head codeEq stack frame ptr ix ctx sp ctl
  exact ⟨w, route.trans test, inv', inject, saved', owner, bits, context, base, controls, dir.trans df⟩

/-- A singleton with an active freed bit returns immediately after the mask test. -/
theorem singleton_warm_return {E H g} (c : Call) (w : Regs) (z : KernelData)
    (post : HeapInv E z H) (inj' : AllInjective z) (member : g ∈ H.metas)
    (head : H.rings g.sc = [g.addr]) (codeEq : E.code = code) (empty : g.avail = 0)
    (active : g.freed &&& actMask g ≠ 0) (stack : SlotStack c H) (frame : SavedWords c z)
    (owner : word w 6 = g.addr) (bits : word w 2 = g.freed.setWidth 64) (ctx : word w 15 = ctxAddr)
    (sp : word w 4 = c.rsp - 88) (ret : c.Returnable) (ctl : savedControls w = savedControls c.args) :
    let i := (g.freed &&& actMask g).ctz.toNat
    ∃ o, ExecWithin image 254 (blk 5 Fn.alloc_slot.b5 w z []) o ∧ c.Returns o ∧
      o.store = activatedStore z g ∧ HeapInv E o.store (activatedHeap H g) ∧ word o.values 0 = BitVec.ofNat 64 i ∧
      o.values[22] = w[22] ∧ i ≤ g.activeIdx ∧ i ≤ g.lastIdx ∧ ∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i := by
  have facts : MetaFacts z g := MetaFacts.of_fields fun f hf => post.2.1.fields f (HeapState.mem_fields_meta member hf)
  obtain ⟨rd, byte⟩ := group_byte post.2.1 member
  obtain ⟨v, step5, selected, _, _, kv⟩ := b5_candidate w z [] g owner bits facts rd byte
  rw [ite_eq_right active] at step5
  obtain ⟨o, finish, returned, store, invariant, result, dir, index, last, fresh⟩ :=
    activated_slot_return .rsi c v z post inj' member head codeEq
      (kv.ctx.trans ctx) selected empty active stack frame
      (kv.rsp.trans sp) ret (kv.controls.trans ctl)
  refine ⟨o, ?_, returned, store, invariant, result, dir.trans kv.df, index, last, fresh⟩
  exact (ExecWithin.next func_alloc_slot step5 finish).mono (by dsimp only [blk]; decide)

/-- A freed active bit returns immediately after selection, including when the
singleton was completely freed. -/
theorem singleton_active_entry {E H g} (c : Call) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (member : g ∈ H.metas) (head : H.rings g.sc = [g.addr]) (arg : word c.args 7 = BitVec.ofNat 64 g.sc)
    (codeEq : E.code = code) (empty : g.avail = 0) (active : g.freed &&& actMask g ≠ 0)
    (stack : SlotStack c H) (ret : c.Returnable) :
    let z := memStore (saved c) (activeAddr g.sc) g.addr
    let z' := if g.freed = allMask32 g then memStore z (activeAddr g.sc) g.addr else z
    let i := (g.freed &&& actMask g).ctz.toNat
    ∃ o, ExecWithin image 360 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) o ∧ c.Returns o ∧
      o.store = activatedStore z' g ∧ HeapInv E o.store (activatedHeap H g) ∧
      word o.values 0 = BitVec.ofNat 64 i ∧ o.values[22] = c.args[22] ∧
      i ≤ g.activeIdx ∧ i ≤ g.lastIdx ∧ ∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i := by
  let base := memStore (saved c) (activeAddr g.sc) g.addr
  let z := if g.freed = allMask32 g then memStore base (activeAddr g.sc) g.addr else base
  have freed : g.freed ≠ 0 := fun h => active (by simp [h])
  obtain ⟨w, route, post, inj', frame, owner, bits, ctx, sp, ctl, df⟩ :=
    singleton_candidate c inv inj member head arg codeEq empty freed stack
  obtain ⟨o, tail, returns, store, invariant, result, dir, activeIdx, last, fresh⟩ :=
    singleton_warm_return c w z post inj' member head codeEq empty active stack frame owner bits ctx sp ret ctl
  exact ⟨o, route.exec tail, returns, store, invariant, result, dir.trans df, activeIdx, last, fresh⟩

/-- A singleton with no active freed bit expands its active prefix before returning. -/
theorem singleton_cold_return {E H g} (c : Call) (e : Regs) (z : KernelData)
    (post : HeapInv E z H) (inj' : AllInjective z) (member : g ∈ H.metas) (head : H.rings g.sc = [g.addr])
    (codeEq : E.code = code) (empty : g.avail = 0) (noActive : g.freed &&& actMask g = 0)
    (incomplete : g.activeIdx < g.lastIdx) (stack : SlotStack c H) (frame : SavedWords c z)
    (ptr3 : word e 6 = g.addr) (ctxE : word e 15 = ctxAddr) (spE : word e 4 = c.rsp - 88)
    (ret : c.Returnable) (ctlE : savedControls e = savedControls c.args) :
    ∃ o j, j ≤ 168 ∧
      (let b := expandedByte g (g.activeIdx + 2 + j)
       let y := {g with activeByte := b}
       let i := (g.freed &&& actMask y).ctz.toNat
       ExecWithin image 4408 (blk 4 Fn.alloc_slot.b4 e z []) o ∧ c.Returns o ∧
         o.store = activatedStore (memStore z (g.group + 8) b) y ∧
         HeapInv E o.store (activatedHeap (activeState H g b) y) ∧
         word o.values 0 = BitVec.ofNat 64 i ∧ o.values[22] = e[22] ∧
         i ≤ y.activeIdx ∧ i ≤ g.lastIdx ∧ ∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i) := by
  have different := (cold_freed post.1 member noActive incomplete).2
  have next := singleton_next post.1 member head
  have facts' : MetaFacts z g := MetaFacts.of_fields fun f hf => post.2.1.fields f (HeapState.mem_fields_meta member hf)
  obtain ⟨f, step4, ptr4, bits, _, kf⟩ := b4_mask e z [] g ptr3 facts'
  rw [ite_eq_right different] at step4
  obtain ⟨rd, byte⟩ := group_byte post.2.1 member
  obtain ⟨u, step5, ptr5, group5, idx5, ku⟩ := b5_candidate f z [] g ptr4 bits facts' rd byte
  rw [ite_eq_left noActive] at step5
  obtain ⟨v, step6, owner, group6, idx6, kv⟩ := b6_alone u z [] g ptr5 facts' next
  have kept := (kf.trans ku).trans kv
  obtain ⟨o, j, bound, path, returns, store, invariant, index, dir, active, last, free⟩ :=
    partial_slot_return c v z post inj' member head codeEq (kept.ctx.trans ctxE) owner (group6.trans group5) (idx6.trans idx5)
      empty incomplete stack frame (kept.rsp.trans spE) ret (kept.controls.trans ctlE)
  refine ⟨o, j, bound, ?_, returns, store, invariant, index, dir.trans kept.df, active, last, free⟩
  exact (ExecWithin.next func_alloc_slot step4 (ExecWithin.next func_alloc_slot step5
    (ExecWithin.next func_alloc_slot step6 path))).mono (by dsimp only [blk]; decide)

theorem singleton_entry {E H g} (c : Call) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (member : g ∈ H.metas) (head : H.rings g.sc = [g.addr])
    (arg : word c.args 7 = BitVec.ofNat 64 g.sc) (codeEq : E.code = code)
    (empty : g.avail = 0) (noActive : g.freed &&& actMask g = 0) (incomplete : g.activeIdx < g.lastIdx)
    (stack : SlotStack c H) (ret : c.Returnable) :
    ∃ o j, j ≤ 168 ∧
      (let b := expandedByte g (g.activeIdx + 2 + j)
       let y := {g with activeByte := b}
       let z := memStore (saved c) (activeAddr g.sc) g.addr
       let i := (g.freed &&& actMask y).ctz.toNat
       ExecWithin image 4470 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) o ∧ c.Returns o ∧
         o.store = activatedStore (memStore z (g.group + 8) b) y ∧
         HeapInv E o.store (activatedHeap (activeState H g b) y) ∧
         word o.values 0 = BitVec.ofNat 64 i ∧ o.values[22] = c.args[22] ∧
         i ≤ y.activeIdx ∧ i ≤ g.lastIdx ∧ ∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i) := by
  let z := memStore (saved c) (activeAddr g.sc) g.addr
  obtain ⟨freed, _⟩ := cold_freed inv.1 member noActive incomplete
  obtain ⟨e, route, post, inj', frame, ptr3, _, ctxE, spE, ctlE, dfE⟩ :=
    singleton_prefix c inv inj member head arg codeEq empty freed stack
  obtain ⟨o, j, cap, tail, returns, store, invariant, result, dir, active, last, fresh⟩ :=
    singleton_cold_return c e z post inj' member head codeEq empty noActive incomplete stack frame ptr3 ctxE spE ret ctlE
  exact ⟨o, j, cap, route.exec tail, returns, store, invariant, result, dir.trans dfE, active, last, fresh⟩

end ProvableZdr.Mallocng.AllocSlot
