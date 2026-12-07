import ProvableZdr.Mallocng.Free.Prefix
import ProvableZdr.Mallocng.Free.Slot
import ProvableZdr.Mallocng.Free.Header

/-! The non-null entry through header invalidation and the occupied-bit assertion. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open ProvableZdr.Llama2c (Regs word Call StepsLe savedControls)

def readyFrame (c : Call) (g : Meta) (s : Slot) :=
  (g.addr, c.rsp - 40, BitVec.ofNat 64 s.idx, s.ptr, ReturnRegs c.args)

noncomputable abbrev headerMem (c : Call) (p : BitVec 64) := invalidate (pushed c.args c.mem) p

theorem prepare {c : HeapCall} {g s n} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots)
    (owner : s.owner = g.addr) (geom : SlotGeom g s) (live : s.occ = .user n)
    (ptr : word c.call.args 7 = s.ptr) (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr) :
    let mid := headerMem c.call s.ptr
    ∃ w, StepsLe image 205 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem [])
        (blk 17 Fn.__libc_free.b17 w mid []) ∧ HeapInv c.E mid (dropUser c.H s.ptr) ∧
      MaskFrame w = readyFrame c.call g s ∧
      word w 0 = (g.avail ||| g.freed).setWidth 64 ∧ word w 2 = g.freed.setWidth 64 ∧
      word w 6 = (selfMask s.idx).setWidth 64 ∧ word w 7 = (allMask32 g).setWidth 64 := by
  dsimp only
  obtain ⟨u, start,  ax, p, sp, kept⟩ := nonnull_get_meta pre code member slot geom ptr nz
  have inv := pushed_heap (v := c.call.args) pre rfl
  have view := slotView_of inv.1.layout inv.2.1 member slot geom
    (inv.1.metaOk g member).2.1 (inv.1.groupOk g member).1
  obtain ⟨v, validate, tail⟩ := slot_run u _ inv member slot owner geom live view p ax
  have gptr : word v 3 = g.addr := congrArg (fun q => q.2.2.1) tail
  have vptr : word v 9 = s.ptr := congrArg (fun q => q.2.2.2.2.2.1) tail
  obtain ⟨w, path, after, frame, masks⟩ := header_run v _ inv slot member geom
    (pre.inj.of_space (push_footprint _ _).space) exclusive code gptr (congrArg Prod.fst tail) vptr
  refine ⟨w, start.trans (validate.trans path), after, frame.trans ?_, masks⟩
  have regs := congrArg (fun q => (q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1,
    (q.2.2.2.2.2.2.1.get 64, q.2.2.2.2.2.2.2.1.get 64,
      (q.2.2.2.2.2.2.2.2.2.2.get 64, mxcsrControlBits (q.2.2.2.2.2.2.2.2.2.1.get 32)),
      q.2.2.2.2.2.2.2.2.1))) tail
  change MaskFrame v = (g.addr, word u 4, BitVec.ofNat 64 s.idx, s.ptr, ReturnRegs u) at regs
  rw [sp,kept] at regs
  exact regs

end ProvableZdr.Mallocng.Free
