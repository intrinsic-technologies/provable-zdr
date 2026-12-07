import ProvableZdr.Mallocng.Free.Validate
import ProvableZdr.Mallocng.Free.Mask

/-! The non-null path from the return of `get_meta` to the first header write. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

def parsed (v : Regs) (g : Meta) (s : Slot) :=
  (BitVec.ofNat 64 s.idx, g.addr, word v 4, BitVec.ofNat 64 s.idx, s.hdr.setWidth 64, s.ptr,
    v[14], v[15], v[22], v[39], v[53])

theorem stride_run {E H g s} (v : Regs) (m : KernelData) (inv : HeapInv E m H) (member : g ∈ H.metas)
    (view : SlotView m H.ctx.secret g s.ptr s.idx s.offset s.hdr) (ptr : word v 9 = s.ptr)
    (addr : word v 0 = g.addr) :
    ∃ w, StepsLe image 32 (blk 2 Fn.__libc_free.b2 v m []) (blk 6 Fn.__libc_free.b6 w m []) ∧
      SlotArgs w = parsed v g s ∧ word w 0 = BitVec.ofNat 64 g.stride := by
  have facts := MetaFacts.of_fields fun f hf => inv.2.1.fields f (HeapState.mem_fields_meta member hf)
  have cls (table : ¬ (g.lastIdx = 0 ∧ g.maplen ≠ 0)) : g.sc < 48 := by
    rcases (inv.1.metaOk g member).2.1 with small | large
    · exact small
    · exact False.elim (table ((inv.1.metaOk g member).2.2.2.2 large))
  have from5 (u : Regs) (args : SlotArgs u = parsed v g s) (table : ¬ (g.lastIdx = 0 ∧ g.maplen ≠ 0)) :
      ∃ w, StepsLe image 10 (blk 5 Fn.__libc_free.b5 u m []) (blk 6 Fn.__libc_free.b6 w m []) ∧
        SlotArgs w = parsed v g s ∧ word w 0 = BitVec.ofNat 64 g.stride := by
    have p : word u 3 = g.addr := congrArg (fun q => q.2.1) args
    obtain ⟨w, step, frame, st⟩ := b5_class u m view p (cls table) table
    exact ⟨w, StepsLe.blockAt func_free step (by decide), frame.trans args, st⟩
  obtain ⟨u, step, args, pa⟩ := b2_slot v m view ptr addr
  change SlotArgs u = parsed v g s at args
  by_cases last : g.lastIdx = 0
  · rw [ite_eq_left last] at step
    obtain ⟨u', step3, same, addr'⟩ := b3_maplen u m pa facts
    by_cases zero : g.maplen = 0
    · rw [ite_eq_left zero] at step3
      obtain ⟨w, path, parts⟩ := from5 u' (same.trans args) (fun h => h.2 zero)
      exact ⟨w, ((StepsLe.blockAt func_free step (n := 8) (by decide)).trans
        ((StepsLe.blockAt func_free step3 (n := 2) (by decide)).trans path)).mono (by decide), parts⟩
    · rw [ite_eq_right zero] at step3
      obtain ⟨w, step4, same', st⟩ := b4_mapped u' m addr' facts last zero
      exact ⟨w, ((StepsLe.blockAt func_free step (n := 8) (by decide)).trans
        ((StepsLe.blockAt func_free step3 (n := 2) (by decide)).trans (StepsLe.blockAt func_free step4 (n := 4) (by decide)))).mono
        (by decide), same'.trans (same.trans args), st⟩
  · rw [ite_eq_right last] at step
    obtain ⟨w, path, parts⟩ := from5 u args (fun h => last h.1)
    exact ⟨w, ((StepsLe.blockAt func_free step (n := 8) (by decide)).trans path).mono (by decide), parts⟩

/-- The live slot's header is validated before it is changed. Lifts all paths through both
stride choices and both reserved-count encodings and preserves the stack and caller registers. -/
theorem slot_run {E H g s n} (v : Regs) (m : KernelData) (inv : HeapInv E m H) (member : g ∈ H.metas)
    (slot : s ∈ H.slots) (owner : s.owner = g.addr) (geom : SlotGeom g s) (live : s.occ = .user n)
    (view : SlotView m H.ctx.secret g s.ptr s.idx s.offset s.hdr) (ptr : word v 9 = s.ptr)
    (addr : word v 0 = g.addr) :
    ∃ w, StepsLe image 64 (blk 2 Fn.__libc_free.b2 v m []) (blk 14 Fn.__libc_free.b14 w m []) ∧
      TailState w = (BitVec.ofNat 64 s.idx, HeapState.slotEnd g s.idx, g.addr, word v 4,
        BitVec.ofNat 64 s.idx, s.ptr, v[14], v[15], v[22], v[39], v[53]) := by
  obtain ⟨u, path, args, stride⟩ := stride_run v m inv member view ptr addr
  have idx : word u 1 = BitVec.ofNat 64 s.idx := congrArg Prod.fst args
  have gp : word u 3 = g.addr := congrArg (fun q => q.2.1) args
  have hdr : word u 6 = s.hdr.setWidth 64 := congrArg (fun q => q.2.2.2.2.1) args
  have facts := MetaFacts.of_fields fun f hf => inv.2.1.fields f (HeapState.mem_fields_meta member hf)
  obtain ⟨u', step, code, tail⟩ := b6_end u m geom live facts gp idx hdr stride
  have checks := tailChecks inv member slot owner geom live
  have endReg : word u' 2 = HeapState.slotEnd g s.idx := congrArg (fun q => q.2.1) tail
  have up : word u' 9 = s.ptr := (congrArg (fun q => q.2.2.2.2.2.1) tail).trans
    (congrArg (fun q => q.2.2.2.2.2.1) args)
  obtain ⟨w, tailPath, fw⟩ := tail_run u' m checks endReg up code
  have frame := congrArg (fun q => (q.1, HeapState.slotEnd g s.idx, q.2.1, q.2.2.1, q.2.2.2.1,
    q.2.2.2.2.2)) args
  exact ⟨w, (path.trans ((StepsLe.blockAt func_free step (n := 10) (by decide)).trans tailPath)).mono
    (by decide), fw.trans (tail.trans frame)⟩

end ProvableZdr.Mallocng.Free
