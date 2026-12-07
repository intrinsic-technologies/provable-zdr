import ProvableZdr.Mallocng.AllocSlot.SingleReuse

/-! A partial head that has no active freed bit can take its successor in a
multi-group ring. The successor is fully active and has freed slots. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

theorem adjacent_candidate {E H g x rest} (wf : HeapWF E H) (member : g ∈ H.metas) (next : x ∈ H.metas)
    (ring : H.rings g.sc = g.addr :: x.addr :: rest) :
    g.next = x.addr ∧ g.addr ≠ x.addr ∧ x.sc = g.sc ∧ x.avail = 0 ∧ x.freed ≠ 0 ∧
      (g.Partial → x.freed &&& actMask x ≠ 0) := by
  have atX : x.addr ∈ H.rings g.sc := ring ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have link := successor_head wf member ring
  obtain ⟨cls, y, hy, addr, sc⟩ := wf.ringClass _ _ atX
  have eq : y = x := wf.layout.meta_unique next hy addr
  subst y
  have nd := wf.rings_nodup cls
  rw [ring] at nd
  have ne : g.addr ≠ x.addr := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self)
  obtain ⟨empty, freed⟩ := wf.ringTail g.sc x.addr (by rw [ring]; exact List.mem_cons_self) x next rfl
  refine ⟨by simpa using link, ne, sc, empty, freed, ?_⟩
  intro partialG cold
  have partialX := partial_of_cold (wf.metaOk x next).2.2.2.1 freed cold
  let pred (a : BitVec 64) := H.metas.any fun m => m.addr == a && decide (m.activeIdx < m.lastIdx)
  have hit (m : Meta) (hm : m ∈ H.metas) (p : m.Partial) : pred m.addr = true :=
    List.any_eq_true.mpr ⟨m, hm, Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, decide_eq_true p⟩⟩
  have cap := wf.ringPartial g.sc
  change ((H.rings g.sc).filter pred).length ≤ 1 at cap
  simp [ring, hit g member partialG, hit x next partialX] at cap

theorem b6_move (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (ptr : word v 6 = g.addr) (facts : MetaFacts m g) (different : g.addr ≠ g.next) :
    ∃ w, (blk 6 Fn.alloc_slot.b6 v m s).blockStep image = .next (blk 7 Fn.alloc_slot.b7 w m s) ∧
      word w 10 = g.next ∧ TryKeeps v w := by
  change Value.get 64 v[6] = _ at ptr
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b6_eval]
  simp only [ptr, facts.next.1, facts.next.2, cmpSpec_ZF, beq_eq_false_iff_ne.mpr different, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?next, ?keep⟩
  case step => alloc_slot_jump
  case next => exact BitVec.setWidth_eq _
  case keep => alloc_slot_regs

theorem b7_rotate (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc : Nat)
    (cls : sc < 48) (ctx : word v 15 = ctxAddr) (index : word v 14 = BitVec.ofNat 64 sc)
    (wr : Writable image.code m (activeAddr sc) 8) :
    ∃ w, (blk 7 Fn.alloc_slot.b7 v m s).blockStep image = .next
      (blk 8 Fn.alloc_slot.b8 w (memStore m (activeAddr sc) (word v 10)) s) ∧
      word w 10 = word v 10 ∧ TryKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[14] = _ at index
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b7_eval]
  simp only [ctx, index, Ntf.activeAddr_b5 cls, wr, ↓reduceIte]
  refine ⟨?_, ?step, ?owner, ?keep⟩
  case step => alloc_slot_jump
  case owner => rfl
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
