import ProvableZdr.Mallocng.AllocSlot.RingTake

/-! Entry to return for a multi-group ring with a reusable head. Head rotation,
skipping a fully freed group, and trying the next group after a partial one
account for at most three writes to the class head. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word ExecWithin AllInjective savedControls KeptBytes)

/-- Test a candidate, including the skip of a completely freed group. -/
theorem multi_from_mask {E H g tail} (c : Call) (v : Regs) (m : KernelData)
    (inv : HeapInv E m H) (inj : AllInjective m) (member : g ∈ H.metas)
    (ring : H.rings g.sc = g.addr :: tail) (multi : tail ≠ []) (codeEq : E.code = code)
    (ptr : word v 6 = g.addr) (ctx : word v 15 = ctxAddr) (sc : word v 14 = BitVec.ofNat 64 g.sc)
    (empty : g.avail = 0) (freed : g.freed ≠ 0) (stack : SlotStack c H) (frame : SavedWords c m)
    (sp : word v 4 = c.rsp - 88) (ret : c.Returnable) (ctl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin image 328 (blk 4 Fn.alloc_slot.b4 v m []) o ∧ c.Returns o ∧
      o.values[22] = v[22] ∧ RingTake E H m g.sc 2 o := by
  have facts := MetaFacts.of_fields (g := g) fun f hf => inv.2.1.fields f (HeapState.mem_fields_meta member hf)
  obtain ⟨w, step4, owner, bits, packed, k4⟩ := b4_mask v m [] g ptr facts
  by_cases full : g.freed = allMask32 g
  · rw [ite_eq_left full] at step4
    cases tail with
    | nil => exact (multi rfl).elim
    | cons a rest =>
      obtain ⟨cls, x, hx, eq, clsX⟩ := inv.1.ringClass g.sc a (ring ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      subst a
      have adjacent := adjacent_candidate inv.1 member hx ring
      obtain ⟨u, step23, pu, k23⟩ := b23_skip w m [] g packed (inv.1.metaOk g member).2.2.1
      have ku := k4.trans k23
      let Y := H.setRing g.sc (x.addr :: (rest ++ [g.addr]))
      let z := memStore m (activeAddr g.sc) x.addr
      have raw := rotate_inv inv inj member ring empty freed
      have iy : HeapInv E z Y := by simpa only [List.cons_append, List.headD_cons] using raw
      have zi : AllInjective z := AllInjective.of_space (KeptBytes.store m (activeAddr g.sc) x.addr).space inj
      have fx : MetaFacts z x := MetaFacts.of_fields fun f hf => iy.2.1.fields f (HeapState.mem_fields_meta (H := Y) hx hf)
      have inside := activeAddr_within cls
      have wr := inv.2.1.ctxRW.2.sub inside.1 inside.2
      rw [codeEq] at wr
      obtain ⟨t, step24, px, mask, k24⟩ := b24_next u m [] g x g.sc cls (ku.ctx.trans ctx) (ku.cls.trans sc)
        (pu.trans owner) adjacent.1 facts wr fx
      have kept := ku.trans k24
      have yr : Y.rings x.sc = x.addr :: (rest ++ [g.addr]) := by simp [Y, HeapState.setRing, clsX]
      have sx : word t 14 = BitVec.ofNat 64 x.sc := clsX ▸ kept.cls.trans sc
      have sy : SlotStack c Y := ⟨stack.room, stack.depth, stack.align, stack.ctx, stack.regions, stack.statics⟩
      obtain ⟨o, run, returns, dir, taken⟩ := multi_from_test c t z iy zi hx yr (by simp) codeEq
        px mask (kept.ctx.trans ctx) sx adjacent.2.2.2.1 adjacent.2.2.2.2.1 sy
        (sameHead_saved inv inj g.sc cls x.addr stack frame) (kept.rsp.trans sp) ret (kept.controls.trans ctl)
      rw [clsX] at taken
      refine ⟨o, ?_, returns, dir.trans kept.df, RingTake.prepend ring taken⟩
      exact (ExecWithin.next func_alloc_slot step4 (ExecWithin.next func_alloc_slot step23
        (ExecWithin.next func_alloc_slot step24 run))).mono (by dsimp only [blk]; decide)
  · rw [ite_eq_right full] at step4
    obtain ⟨o, run, returns, dir, taken⟩ := multi_from_test c w m inv inj member ring multi codeEq
      owner bits (k4.ctx.trans ctx) (k4.cls.trans sc) empty freed stack frame (k4.rsp.trans sp) ret (k4.controls.trans ctl)
    exact ⟨o, (ExecWithin.next func_alloc_slot step4 run).mono (by dsimp only [blk]; decide),
      returns, dir.trans k4.df, taken.mono (by decide)⟩

/-- From normal entry, an empty available mask and a nonzero freed mask on the
head of a multi-group ring return a fresh slot in this class within 390 steps. -/
theorem multi_reuse {E H g a rest} (c : Call) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (member : g ∈ H.metas) (ring : H.rings g.sc = g.addr :: a :: rest) (arg : word c.args 7 = BitVec.ofNat 64 g.sc)
    (codeEq : E.code = code) (empty : g.avail = 0) (freed : g.freed ≠ 0) (stack : SlotStack c H) (ret : c.Returnable) :
    ∃ o, ExecWithin image 390 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) o ∧ c.Returns o ∧
      o.values[22] = c.args[22] ∧ RingTake E H (saved c) g.sc 3 o := by
  obtain ⟨_, x, hx, eq, clsX⟩ := inv.1.ringClass g.sc a (ring ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  subst a
  have adj := adjacent_candidate inv.1 member hx ring
  obtain ⟨v, route, iy, zi, frame, px, sc, ctx, sp, ctl, df⟩ :=
    rotate_prefix c inv inj member ring arg codeEq empty freed stack
  let Y := H.setRing g.sc (x.addr :: (rest ++ [g.addr]))
  have yr : Y.rings x.sc = x.addr :: (rest ++ [g.addr]) := by simp [Y, HeapState.setRing, clsX]
  have sy : SlotStack c Y := ⟨stack.room, stack.depth, stack.align, stack.ctx, stack.regions, stack.statics⟩
  have sx : word v 14 = BitVec.ofNat 64 x.sc := clsX ▸ sc
  obtain ⟨o, run, returns, dir, taken⟩ := multi_from_mask (H := Y) c v _ iy zi hx yr (by simp)
    codeEq px ctx sx adj.2.2.2.1 adj.2.2.2.2.1 sy frame sp ret ctl
  rw [clsX] at taken
  exact ⟨o, route.exec run, returns, dir.trans df, RingTake.prepend ring taken⟩

end ProvableZdr.Mallocng.AllocSlot
