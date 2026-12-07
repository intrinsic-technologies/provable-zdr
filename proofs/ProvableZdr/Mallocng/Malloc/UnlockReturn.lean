import ProvableZdr.Mallocng.Free.Footprint
import ProvableZdr.Mallocng.Malloc.UnlockSite
import ProvableZdr.Mallocng.Malloc.SelectedReturn
import ProvableZdr.Mallocng.Malloc.Oversize

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call Range NumDisjoint AllInjective KeptBytes savedControls ExecWithin)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot (SavedWords)

/-- An already selected slot returns through the unlock call and the common
enframe path. The only additional store is the real unlock return address. -/
theorem unlock_return {E H m g} (c : Call) (v : Regs) (i n : Nat) (inv : HeapInv E m H)
    (hg : g ∈ H.metas) (layout : UserLayout g n) (idx : i ≤ g.lastIdx) (avail : g.avail.getLsbD i=false)
    (freed : g.freed.getLsbD i=false) (fits : n+4 ≤ g.stride) (vacant : ∀ t ∈ H.slots, g.addr=t.owner → i≠t.idx)
    (inj : AllInjective m) (code : E.code=image.code) (lock : word v 14=mallocLockAddr)
    (index : word v 13=BitVec.ofNat 64 i) (req : word v 5=BitVec.ofNat 64 n) (greg : word v 15=g.addr)
    (ix : (word v 12).setWidth 8=BitVec.ofNat 8 i) (saved : SavedWords c m)
    (stack : ∀ r ∈ H.regions, ∀ j : Fin 7, NumDisjoint r.range (slot c j,8)) (room : 80 ≤ c.rsp.toNat)
    (read : Readable m (word v 4-8) 8) (wr : Writable image.code m (word v 4-8) 8)
    (apart : ∀ f ∈ H.fields, NumDisjoint f.range (word v 4-8,8))
    (users : ∀ a ∈ H.allocs, NumDisjoint a (word v 4-8,8))
    (sp : word v 4=c.rsp-72) (ret : c.Returnable) (ctl : savedControls v=savedControls c.args) :
    ∃ o W s, ExecWithin image 272 (blk 48 Fn.__libc_malloc_impl.b48 v m []) o ∧ c.Returns o ∧
      s.owner=g.addr ∧ s.idx=i ∧ word o.values 0=s.ptr ∧ o.values[22]=v[22] ∧
      KeptBytes m o.store ((word v 4-8,8)::W) ∧ (∀ x ∈ W, SlotInterior g i x) ∧ HeapInv E o.store (H.addSlot s) ∧
      NewAlloc E o.store H (H.addSlot s) s.ptr n ∧ BytesKept m o.store H.allocs := by
  obtain ⟨u,first,after,callee,top,df⟩ := unlock_run v inv inj lock read wr apart
  have kb := KeptBytes.store m (word v 4-8) unlockPC
  have base : word v 4-8=c.rsp-80 := by rw [sp]; bv_omega
  have saved' := saved.kept kb (by
    intro j x hx; obtain rfl := List.mem_singleton.mp hx
    apply inj.apart (saved.rd j).1 wr.1
    right
    change (word v 4-8).toNat+8 ≤ (slot c j).toNat
    have loc : (c.rsp-80).toNat=c.rsp.toNat-80 := ProvableZdr.Llama2c.rsp_sub_toNat room
    rw [base,loc]
    have bound := j.isLt
    rw [slot,ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 8*j.val≤c.rsp.toNat)]; omega)
  have userFrame : BytesKept m (memStore m (word v 4-8) unlockPC) H.allocs := by
    apply Free.bytes_of_disjoint kb inj
    · intro a ha; obtain ⟨r,hr,_,_,up⟩ := inv.1.allocsGroup a ha; exact Nat.le_trans up (inv.1.regionsLow _ hr)
    · intro a ha x hx; obtain rfl := List.mem_singleton.mp hx; exact ⟨wr.1,users a ha⟩
  obtain ⟨_,bp,r12,r13,_,r15,control⟩ := callee
  obtain ⟨o,W,s,run,returns,owner,si,p,dir,stores,sites,final,alloc,bytes⟩ := selected_return c u i n after hg layout idx avail freed fits
    vacant (inj.of_space kb.space) code (r13.trans index) (bp.trans req) (r15.trans greg) (by rw [r12,ix]) saved' stack (top.trans sp) ret (control.trans ctl)
  exact ⟨o,W,s,first.exec run,returns,owner,si,p,dir.trans df,kb.trans stores,sites,final,alloc,
    fun a ha j hj => (bytes a ha j hj).trans (userFrame a ha j hj)⟩

end ProvableZdr.Mallocng.Malloc
