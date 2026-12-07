import ProvableZdr.Mallocng.Malloc.OffsetSetup
import ProvableZdr.Mallocng.Malloc.SlotChoice

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe KeptBytes AllInjective)

def EnframeKeeps (v w : Regs) := ∀ i (hi : i<Reg.count), i≠0 → i≠1 → i≠2 → i≠6 → i≠7 → i≠8 →
  i≠12 → i≠13 → i≠16 → i≠19 → i≠20 → i≠21 → w[i]=v[i]

theorem EntryKeeps.word {v w : Regs} (h : EntryKeeps v w) (i : Nat) (hi : i<Reg.count := by decide)
    (a0 : i≠0 := by decide) (a1 : i≠1 := by decide) (a2 : i≠2 := by decide) (a6 : i≠6 := by decide)
    (a7 : i≠7 := by decide) (a13 : i≠13 := by decide) (zf : i≠19 := by decide) :
    word w i hi=word v i hi := congrArg (Value.get 64) (h i hi a0 a1 a2 a6 a7 a13 zf)

/-- The release allocator's entire common enframe path. The slot is vacant
at block 56. The epilogue at block 70 has its live pointer in RAX, the DF
and RSP from block 56, and a frame for every in-band write. -/
theorem enframe_run {E H m g} (v : Regs) (st : List (Frame KernelData)) (i n : Nat) (inv : HeapInv E m H)
    (hg : g ∈ H.metas) (layout : UserLayout g n) (idx : i≤g.lastIdx) (avail : g.avail.getLsbD i=false)
    (freed : g.freed.getLsbD i=false) (fits : n+4≤g.stride)
    (vacant : ∀ t ∈ H.slots, g.addr=t.owner → i≠t.idx) (inj : AllInjective m) (code : E.code=image.code)
    (str : word v 2=BitVec.ofNat 64 g.stride) (index : word v 13=BitVec.ofNat 64 i)
    (req : word v 5=BitVec.ofNat 64 n) (greg : word v 15=g.addr) (ix : (word v 12).setWidth 8=BitVec.ofNat 8 i) :
    ∃ w z W s, StepsLe image 208 (blk 56 Fn.__libc_malloc_impl.b56 v m st) (blk 70 Fn.__libc_malloc_impl.b70 w z st) ∧
      EnframeKeeps v w ∧ s.owner=g.addr ∧ s.idx=i ∧ word w 0=s.ptr ∧ KeptBytes m z W ∧
      (∀ x ∈ W, SlotInterior g i x) ∧ HeapInv E z (H.addSlot s) ∧ NewAlloc E z H (H.addSlot s) s.ptr n ∧ BytesKept m z H.allocs := by
  let raw := rawByte m (g.slotStart i) ((word v 3).setWidth 8)
  let slack := (g.stride-4-n)/16
  let a := AllocSlot.cycleOffset raw.toNat slack
  have bound := inv.1.extentLow hg
  have cap : g.stride<2^64 := by rw [Nat.mul_succ] at bound; unfold Memory.userLimit at bound; omega
  have small : slack<2^64 := by dsimp [slack]; omega
  obtain ⟨u,begin_,ready⟩ := setup_offset v st i n inv hg idx fits str index req greg
  have off : (word u 2).setWidth 32=BitVec.ofNat 32 raw.toNat := by
    rw [ready.raw]
    exact (show ∀ x : BitVec 8, (x.setWidth 64).setWidth 32=BitVec.ofNat 32 x.toNat by decide) _
  have half : word u 1 >>> 5=BitVec.ofNat 64 (slack/2) := by
    rw [ready.delta]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,slack]; omega
  obtain ⟨y,reduce,off',ky⟩ := reduce_run u m st raw.toNat slack raw.isLt small off ready.slack half
  obtain ⟨s,owner,si,live,geom,ptr,tail⟩ := layout.choose inv.1 hg idx avail freed fits raw.toNat
  have at12 : (word y 12).setWidth 8=BitVec.ofNat 8 s.idx := by
    rw [ky.word 12,ready.kept.word 12,ix,si]
  have at0 : word y 0=g.slotStart s.idx := by rw [ky.word 0,ready.start,si]
  have stop : word y 6=HeapState.slotEnd g s.idx := by rw [ky.word 6,ready.stop,si]
  have shifted : s.ptr=shiftedPtr (g.slotStart s.idx) a := by rw [si]; exact ptr
  obtain ⟨q,w,z,W,finish,kq,kw,ax,frame,sites,i',alloc,kept⟩ := install_from_offset y st a inv hg owner.symm geom live
    inj code (by rwa [si]) tail (AllocSlot.cycleOffset_bounds _ _).2 at0 off' shifted stop
    ((ky.word 15).trans ((ready.kept.word 15).trans greg)) at12 ((ky.word 5).trans ((ready.kept.word 5).trans req))
  refine ⟨w,z,W,s,(begin_.trans reduce).trans finish,?_,owner,si,ax,frame,si ▸ sites,i',alloc,kept⟩
  intro j hj h0 h1 h2 h6 h7 h8 h12 h13 h16 hz hsf hof
  exact (((kw j hj h1 h2 h12 hz hsf hof).trans (kq j hj h0 h2 hz)).trans
    (ky j hj h1 h2 h8 h16)).trans (ready.kept j hj h0 h1 h2 h6 h7 h13 hz)

end ProvableZdr.Mallocng.Malloc
