import ProvableZdr.Mallocng.Malloc.FastSelect

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective StepsLe KeptBytes)
open AllocSlot (remainingAvail setAvail)

theorem FastKeeps.trans {v w u : Regs} (a : FastKeeps v w) (b : FastKeeps w u) : FastKeeps v u :=
  fun j hj h0 h1 h2 h3 h12 h13 h19 => (b j hj h0 h1 h2 h3 h12 h13 h19).trans (a j hj h0 h1 h2 h3 h12 h13 h19)

theorem FastKeeps.word {v w : Regs} (h : FastKeeps v w) (j : Nat) (hj : j < Reg.count := by decide)
    (h0 : j≠0 := by decide) (h1 : j≠1 := by decide) (h2 : j≠2 := by decide) (h3 : j≠3 := by decide)
    (h12 : j≠12 := by decide) (h13 : j≠13 := by decide) (h19 : j≠19 := by decide) :
    word w j hj=word v j hj := congrArg (Value.get 64) (h j hj h0 h1 h2 h3 h12 h13 h19)

/-- Malloc's inline available-slot path removes precisely the lowest available
bit. The resulting meta is vacant at that index and remains in the updated heap. -/
theorem fast_run {E H m g} (v : Regs) (st : List (Frame KernelData)) (inv : HeapInv E m H) (inj : AllInjective m)
    (member : g ∈ H.metas) (nz : g.avail≠0) (code : E.code=image.code) (ptr : word v 15=g.addr) :
    let i := g.avail.ctz.toNat
    let z := memStore m (g.addr+24) (remainingAvail g)
    let H' := H.updMetas (setAvail g.addr (remainingAvail g))
    let h := {g with avail := remainingAvail g}
    ∃ w, StepsLe image 32 (blk 46 Fn.__libc_malloc_impl.b46 v m st) (blk 48 Fn.__libc_malloc_impl.b48 w z st) ∧
      HeapInv E z H' ∧ h∈H'.metas ∧ i≤h.lastIdx ∧ h.avail.getLsbD i=false ∧ h.freed.getLsbD i=false ∧
      (∀ t ∈ H'.slots, h.addr=t.owner → i ≠ t.idx) ∧ word w 13=BitVec.ofNat 64 i ∧ word w 12=word w 13 ∧ FastKeeps v w := by
  dsimp only
  have f := MetaFacts.of_fields fun field hf => inv.2.1.fields field (HeapState.mem_fields_meta member hf)
  obtain ⟨a,first,mask,bit,ka⟩ := b46_fast v m st ptr f nz
  have hi := BitVec.ctz_lt_iff_ne_zero.mpr nz
  have ids : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem member)
  have sub := struct_sub (inv.1.layout.struct_low ids) (by decide : 24+4≤metaBytes)
  have wr := (HeapInv.struct_writable inv.1.layout inv.2.1 ids).2.sub sub.1 sub.2
  rw [code] at wr
  have cm := AllocSlot.setAvail_mem inv.1.layout inv.2.1 inj member (remainingAvail g)
  obtain ⟨rd,val⟩ := AllocSlot.debruijn_load cm (AllocSlot.slotHash g.avail.ctz.toNat).toNat (AllocSlot.slotHash_lookup _ hi).1
  simp only [BitVec.ofNat_toNat] at rd val
  have inside : Within (ctxAddr+12,4) (ctxAddr,ctxSize) := by unfold Within; decide +kernel
  obtain ⟨w,second,idx,copy,kw⟩ := b47_fast a m st ((ka.word 15).trans ptr) mask bit nz wr (inv.2.1.ctxRW.1.sub inside.1 inside.2) rd val
  have subset : remainingAvail g &&& g.avail = remainingAvail g := by
    unfold remainingAvail
    rw [AllocSlot.clearLow_eq _ nz,BitVec.and_assoc,BitVec.and_comm _ g.avail,←BitVec.and_assoc,BitVec.and_self]
  have after := inv.2.2.of_kept (KeptBytes.store m (g.addr+24) (remainingAvail g))
  obtain ⟨_,last,free,vacant⟩ := AllocSlot.available_index inv.1 member nz
  have own := mem_updMetas (Φ:=setAvail g.addr (remainingAvail g)) member
  rw [show setAvail g.addr (remainingAvail g) g = {g with avail := remainingAvail g} by simp [setAvail]] at own
  refine ⟨w,(StepsLe.blockAt (n:=12) func_malloc first (by decide)).trans (StepsLe.blockAt (n:=20) func_malloc second (by decide)),
    ⟨AllocSlot.setAvail_wf inv.1 member _ subset,cm,after.congr rfl rfl rfl rfl⟩,own,last,
    ?_,free,fun t ht eq ne => vacant t ht eq.symm ne.symm,idx,copy,ka.trans kw⟩
  change (remainingAvail g).getLsbD g.avail.ctz.toNat=false
  rw [remainingAvail,AllocSlot.clearLow_eq _ nz]
  simp [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_twoPow]

end ProvableZdr.Mallocng.Malloc
