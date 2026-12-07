import ProvableZdr.Mallocng.Free.Stack
import ProvableZdr.Mallocng.Free.Direction

/-! Enter a non-null free and run the concrete get_meta call and all slot checks. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe SatisfiesWithin CalleeSavedKept savedControls)

noncomputable def getMetaDF : FnSpec KernelData :=
  {getMetaSpec with post := fun c o => getMetaSpec.post c o ∧ o.values[22] = c.call.args[22]}

theorem getMetaDF_within : SatisfiesWithin image "get_meta" getMetaDF (fun _ => getMetaBound) := by
  intro c v m pre
  obtain ⟨t, o, entry, run, post⟩ := get_meta_within c v m pre
  obtain ⟨⟨rfl,rfl⟩, _⟩ := pre
  exact ⟨t, o, entry, run, post, Direction.helper_df (by simp) entry run⟩

theorem returnRegs_of_saved {v w : Regs} (cs : CalleeSavedKept v w) (df : w[22] = v[22]) :
    ReturnRegs w = ReturnRegs v := by
  simp only [ReturnRegs, cs.2.2.2.2.1, cs.2.2.2.2.2.1, cs.2.2.2.2.2.2, df]

theorem push_same {v w : Regs} (m : KernelData) (sp : word w 4 = word v 4)
    (cs : CalleeSavedKept v w) : pushed w m = pushed v m := by
  simp only [pushed, save4, sp, cs.1, cs.2.1, cs.2.2.1, cs.2.2.2.1]

theorem nonnull_get_meta {c : HeapCall} {s : Slot} {g : Meta}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (code : c.E.code = image.code)
    (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots) (geom : SlotGeom g s)
    (ptr : word c.call.args 7 = s.ptr) (nz : s.ptr ≠ 0) :
    ∃ w, StepsLe image 116 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem [])
        (blk 2 Fn.__libc_free.b2 w (pushed c.call.args c.call.mem) []) ∧
      word w 0 = g.addr ∧ word w 9 = s.ptr ∧ word w 4 = c.call.rsp - 40 ∧
      ReturnRegs w = ReturnRegs c.call.args := by
  obtain ⟨v, edge, p, sp, cs, df⟩ := b0_step c.call.args c.call.mem []
  rw [ite_eq_right (ptr ▸ nz)] at edge
  have sp' : word v 4 = c.call.rsp := sp
  have write (k : Nat) (hk : k ∈ [8,16,24,32,48]) :
      Writable image.code c.call.mem (word v 4 - BitVec.ofNat 64 k) 8 := by
    rw [← code, sp']
    have bounds : k ≤ freeScratch ∧ 8 ≤ k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    have sub := stack_within pre bounds.1 bounds.2
    exact pre.stack.2.2.sub sub.1 sub.2
  obtain ⟨u, call, arg, nine, usp, frame⟩ := b1_get_meta v c.call.mem [] write
  let mid := pushed v c.call.mem
  have inv := pushed_heap pre sp'
  have view := slotView_of inv.1.layout inv.2.1 member slot geom
    (inv.1.metaOk g member).2.1 (inv.1.groupOk g member).1
  let d : GetMetaCtx := ⟨⟨u,mid⟩, c.H.ctx.secret, g, s.idx, s.offset, s.hdr⟩
  have ret : d.call.ret = getMetaPC := by
    change memLoad mid (word u 4) 64 = getMetaPC
    rw [usp]
    apply memLoad_memStore_kernel image.code _ _ (by decide) (by decide)
    exact ((((write 48 (by simp)).memStore _ (word v 13)).memStore _ (word v 12)).memStore _ (word v 5)).memStore _ (word v 3)
  have p' := p.trans ptr
  have ready : getMetaDF.pre d u mid := by
    refine ⟨⟨rfl,rfl⟩, ⟨?_, by rw [ret]; decide +kernel⟩, ?_⟩
    · change Readable mid (word u 4) 8
      rw [usp, sp']
      have sub := stack_within pre (k := 48) (n := 8) (by decide) (by decide)
      exact (push_footprint v c.call.mem).readable (pre.stack.2.1.sub sub.1 sub.2)
    · change SlotView _ _ _ (word u 7) _ _ _
      rw [arg, p']; exact view
  obtain ⟨o, ⟨⟨back, mem, ax, r9, _⟩, dir⟩, resume⟩ := StepsLe.call getMetaDF_within func_free call ready
  have tag : Frame.accepts (some ⟨64, getMetaPC⟩) o.tag = true := by
    rw [back.1, ret]; rfl
  have path := resume _ tag (by rw [Thread.enter_of_func func_free]; rfl)
  have store : o.store = pushed c.call.args c.call.mem := mem.trans (push_same c.call.mem sp cs)
  rw [store] at path
  refine ⟨o.values, ((StepsLe.blockAt func_free edge (n := 2) (by decide)).trans path).mono (by change 2 + (max 1 ((Fn.__libc_free.ir place___libc_free).counts 1).length + (getMetaBound + 1)) ≤ 116; decide), ax, ?_, ?_, ?_⟩
  · exact (congrArg (Value.get 64) r9).trans (nine.trans p')
  · change word o.values 4 = _
    rw [back.2.1]; change word u 4 + 8 = _
    rw [usp, sp']; bv_omega
  · exact (returnRegs_of_saved back.2.2 dir).trans (frame.trans (returnRegs_of_saved cs df))

end ProvableZdr.Mallocng.Free
