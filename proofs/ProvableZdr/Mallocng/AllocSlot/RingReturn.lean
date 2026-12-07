import ProvableZdr.Mallocng.AllocSlot.RingChoice
import ProvableZdr.Mallocng.AllocSlot.TryFrame

/-! From the activity test of a multi-group ring, select either its current
head or its fully active successor and return the chosen slot. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call ExecWithin AllInjective savedControls KeptBytes)

theorem ring_candidate_return {E H g x rest} (c : Call) (v : Regs) (m : KernelData)
    (inv : HeapInv E m H) (inj : AllInjective m) (member : g ∈ H.metas) (neighbor : x ∈ H.metas)
    (ring : H.rings g.sc = g.addr :: x.addr :: rest) (codeEq : E.code = code)
    (ptr : word v 6 = g.addr) (bits : word v 2 = g.freed.setWidth 64)
    (ctx : word v 15 = ctxAddr) (sc : word v 14 = BitVec.ofNat 64 g.sc)
    (empty : g.avail = 0) (freed : g.freed ≠ 0) (stack : SlotStack c H) (frame : SavedWords c m)
    (sp : word v 4 = c.rsp - 88) (ret : c.Returnable) (ctl : savedControls v = savedControls c.args) :
    let cold := g.freed &&& actMask g = 0
    let y := if cold then x else g
    let H' := if cold then H.setRing g.sc (x.addr :: (rest ++ [g.addr])) else H
    let z := if cold then memStore m (activeAddr g.sc) x.addr else m
    let i := (y.freed &&& actMask y).ctz.toNat
    ∃ o, ExecWithin image 284 (blk 5 Fn.alloc_slot.b5 v m []) o ∧ c.Returns o ∧
      o.store = activatedStore z y ∧ HeapInv E o.store (activatedHeap H' y) ∧
      word o.values 0 = BitVec.ofNat 64 i ∧ o.values[22] = v[22] ∧
      i ≤ y.activeIdx ∧ i ≤ y.lastIdx ∧ ∀ t ∈ H.slots, t.owner = y.addr → t.idx ≠ i := by
  have facts := MetaFacts.of_fields (g := g) fun f hf => inv.2.1.fields f (HeapState.mem_fields_meta member hf)
  obtain ⟨rd, byte⟩ := group_byte inv.2.1 member
  obtain ⟨w, step5, owner, _, _, k5⟩ := b5_candidate v m [] g ptr bits facts rd byte
  dsimp only
  by_cases cold : g.freed &&& actMask g = 0
  · simp only [ite_eq_left cold] at step5 ⊢
    obtain ⟨nx, ne, classX, availX, _, activeX⟩ := adjacent_candidate inv.1 member neighbor ring
    obtain ⟨u, step6, next, k6⟩ := b6_move w m [] g owner facts (nx ▸ ne)
    have ku := k5.trans k6
    have cls := (inv.1.ringClass _ _ (ring ▸ List.mem_cons_self)).1
    have inside := activeAddr_within cls
    have write := inv.2.1.ctxRW.2.sub inside.1 inside.2
    rw [codeEq] at write
    obtain ⟨a, step7, ownerA, k7⟩ := b7_rotate u m [] g.sc cls (ku.ctx.trans ctx) (ku.cls.trans sc) write
    have addr := next.trans nx
    rw [addr] at step7 ownerA
    let z := memStore m (activeAddr g.sc) x.addr
    let Y := H.setRing g.sc (x.addr :: (rest ++ [g.addr]))
    have yr : Y.rings x.sc = x.addr :: (rest ++ [g.addr]) := by simp [Y, HeapState.setRing, classX]
    have raw := rotate_inv inv inj member ring empty freed
    have hi : HeapInv E z Y := by simpa only [List.cons_append, List.headD_cons] using raw
    have zi : AllInjective z := AllInjective.of_space (KeptBytes.store m (activeAddr g.sc) x.addr).space inj
    have si : SlotStack c Y := ⟨stack.room, stack.depth, stack.align, stack.ctx, stack.regions, stack.statics⟩
    have held := sameHead_saved inv inj g.sc cls x.addr stack frame
    have active := activeX (partial_of_cold (inv.1.metaOk g member).2.2.2.1 freed cold)
    have kept := ku.trans k7
    obtain ⟨o, finish, returns, store, post, index, df, activeI, last, fresh⟩ :=
      activated_slot_return (H := Y) (g := x) .r10 c a z hi zi neighbor yr codeEq (kept.ctx.trans ctx)
        ownerA availX active si held (kept.rsp.trans sp) ret (kept.controls.trans ctl)
    refine ⟨o, ?_, returns, store, post, index, df.trans kept.df, activeI, last, fresh⟩
    exact (ExecWithin.next func_alloc_slot step5 (ExecWithin.next func_alloc_slot step6
      (ExecWithin.next func_alloc_slot step7 finish))).mono (by dsimp only [blk]; decide)
  · simp only [ite_eq_right cold] at step5 ⊢
    obtain ⟨o, finish, returns, store, post, index, df, activeI, last, fresh⟩ :=
      activated_slot_return .rsi c w m inv inj member ring codeEq (k5.ctx.trans ctx)
        owner empty cold stack frame (k5.rsp.trans sp) ret (k5.controls.trans ctl)
    exact ⟨o, (ExecWithin.next func_alloc_slot step5 finish).mono (by dsimp only [blk]; decide),
      returns, store, post, index, df.trans k5.df, activeI, last, fresh⟩

end ProvableZdr.Mallocng.AllocSlot
