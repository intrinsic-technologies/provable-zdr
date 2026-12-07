import ProvableZdr.Mallocng.Free.Unlock
import ProvableZdr.Mallocng.ScratchDepth.FreeWrites

/-! The slow release returns directly or provides a mapping for the outer munmap call. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe ExecWithin Range KeptBytes)

/-- State after recursive release, including everything required by either continuation. -/
structure Released (c : HeapCall) (g : Meta) (s : Slot) (mi : BitVec 64 × BitVec 64)
    (H : HeapState) (w : Regs) (m : KernelData) : Prop where
  rel : NtfRel (dropUser c.H s.ptr) g s.idx H mi
  inv : HeapInv c.E m H
  frame : ∃ W, KeptBytes c.call.mem m W ∧ ∀ a ∈ W, PureWrite c a
  saved : Restorable c.call m
  ptr : word w 5 = mi.1
  len : word w 3 = mi.2
  sp : word w 4 = c.call.rsp-40
  regs : ReturnRegs w = ReturnRegs c.call.args
  mappedFrame : g.maplen ≠ 0 → ∃ W, KeptBytes c.call.mem m W ∧ ∀ a ∈ W, LocalWrite c mappedFreeScratch a

theorem slow_run {c : HeapCall} {g s n} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (bound : BoundaryApart c) (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots)
    (owner : s.owner = g.addr) (geom : SlotGeom g s) (live : s.occ = .user n)
    (ptr : word c.call.args 7 = s.ptr) (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr) (slow : ¬ fastCase g s.idx) :
    ∃ mi H w m, StepsLe image 65265 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem [])
        (if mi.2 = 0 then blk 21 Fn.__libc_free.b21 w m [] else blk 33 Fn.__libc_free.b33 w m []) ∧
      Released c g s mi H w m := by
  obtain ⟨v, start, inv, frame⟩ := slow_prepare pre code member slot owner geom live ptr nz exclusive slow
  have transit := dropUser_transit pre.inv.1 slot rfl (show s.occ.isUser = true by rw [live]; rfl)
  rw [owner] at transit
  have saves := push_footprint c.call.args c.call.mem
  have headers := header_footprint (pushed c.call.args c.call.mem) s.ptr
  have base := saves.trans headers
  obtain ⟨u,m,H,mi,call,rel,inv',writes,val,len,sp,lock,kept⟩ := release_call v pre code inv base
    rfl member geom transit frame
  obtain ⟨w,unlock,after,three,five,endSp,regs⟩ := unlock_run u m pre code (base.trans writes)
    inv' rel.keeps.regions sp lock
  rw [len] at unlock
  let finalMem := unlockedMem c.call m
  let W := headerWrites s.ptr ++ (calleeWrites c.call g (dropUser c.H s.ptr) ++ [(childSP c.call,8)])
  have deep : ∀ a ∈ W, DeepWrite c g a := by
    intro a ha
    rcases List.mem_append.mp ha with hd | callee
    · exact .inr (.inr (header_metaWrite pre.inv.1 slot hd))
    rcases List.mem_append.mp callee with rec | last
    · change a ∈ (childSP c.call,8) :: childStack c.call g :: c.H.footprint at rec
      rcases List.mem_cons.mp rec with rfl | rec
      · exact push_deep pre g
      rcases List.mem_cons.mp rec with rfl | foot
      · exact .inl ⟨Nat.le_refl _,Nat.le_refl _⟩
      · exact foot_deep pre.inv.1 foot
    · obtain rfl := List.mem_singleton.mp last; exact push_deep pre g
  have changes : KeptBytes (pushed c.call.args c.call.mem) finalMem W :=
    headers.trans (writes.trans (KeptBytes.store m (childSP c.call) unlockPC))
  have stack := (pushed_restorable pre).of_kept changes (pre.inj.of_space saves.space)
    (fun k hk a ha => deep_saved pre bound hk (deep a ha))
  refine ⟨mi,H,w,finalMem,(start.trans (call.trans unlock)).mono ?_,
    rel,after,⟨_,saves.trans changes,?_⟩,stack,five.trans val,three.trans len,endSp,regs.trans kept,?_⟩
  · unfold Ntf.ntfBound; omega
  · intro a ha; rcases List.mem_append.mp ha with hd | tail
    · exact .inl (save_inside pre hd)
    · exact deep_pure pre (deep a tail)
  · intro mapped
    refine ⟨_,saves.trans changes,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with saved | other
    · exact .inl (mapped_save_inside pre saved)
    · exact mapped_deep_write pre mapped (deep a other)

theorem released_return {Rule} {c : HeapCall} {g s mi H w m}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (bound : BoundaryApart c)
    (ptr : word c.call.args 7 = s.ptr) (ready : Released c g s mi H w m) :
    ∃ o, ExecWithin image 6 (blk 21 Fn.__libc_free.b21 w m []) o ∧ (freeSpec Rule).post c o [] := by
  obtain ⟨o,run,back,store,df⟩ := restored_return ready.saved pre.ret ready.sp ready.regs
  obtain ⟨W, kb, wr⟩ := ready.frame
  refine ⟨o,run,pure_post pre bound (store ▸ kb) wr back df (store ▸ ready.inv)
    ready.rel.keeps.regions (ntf_charges ready.rel).2 (congrArg Ctx.initDone ready.rel.keeps.ctx) (by
      simp only [HeapState.dataPages,ready.rel.keeps.regions,(ntf_charges ready.rel).1]; rfl) ?_⟩
  rw [ntf_allocs ready.rel, ptr]; exact allocs_dropUser

/-- A nonzero release length reaches the errno/munmap path. A zero length completes the full
public postcondition, regardless of how many times the release helper recursed. -/
theorem slow_cases {Rule} {c : HeapCall} {g s n} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (bound : BoundaryApart c) (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots)
    (owner : s.owner = g.addr) (geom : SlotGeom g s) (live : s.occ = .user n) (ptr : word c.call.args 7 = s.ptr)
    (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr) (slow : ¬ fastCase g s.idx) :
    (∃ o, ExecWithin image 65271 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem []) o ∧ (freeSpec Rule).post c o []) ∨
    ∃ mi H w m, mi.2 ≠ 0 ∧ StepsLe image 65265 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem [])
      (blk 33 Fn.__libc_free.b33 w m []) ∧ Released c g s mi H w m := by
  obtain ⟨mi,H,w,m,run,ready⟩ := slow_run pre code bound member slot owner geom live ptr nz exclusive slow
  by_cases z : mi.2 = 0
  · rw [ite_eq_left z] at run
    obtain ⟨o,end_,post⟩ := released_return (Rule := Rule) pre bound ptr ready
    exact .inl ⟨o,run.exec end_,post⟩
  · rw [ite_eq_right z] at run; exact .inr ⟨mi,H,w,m,z,run,ready⟩

end ProvableZdr.Mallocng.Free
