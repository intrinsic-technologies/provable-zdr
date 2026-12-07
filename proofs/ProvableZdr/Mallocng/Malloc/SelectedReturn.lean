import ProvableZdr.Mallocng.Malloc.StrideRun
import ProvableZdr.Mallocng.Malloc.Return

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call Range NumDisjoint AllInjective KeptBytes savedControls ExecWithin)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot (SavedWords)

/-- From the end of selection, malloc frames the vacant slot and returns the new
allocation. Every store is inside the selected group and misses the caller's saved words. -/
theorem selected_return {E H m g} (c : Call) (v : Regs) (i n : Nat) (inv : HeapInv E m H)
    (hg : g ∈ H.metas) (layout : UserLayout g n) (idx : i ≤ g.lastIdx) (avail : g.avail.getLsbD i = false)
    (freed : g.freed.getLsbD i = false) (fits : n + 4 ≤ g.stride)
    (vacant : ∀ t ∈ H.slots, g.addr = t.owner → i ≠ t.idx) (inj : AllInjective m) (code : E.code = image.code)
    (index : word v 13 = BitVec.ofNat 64 i) (req : word v 5 = BitVec.ofNat 64 n) (greg : word v 15 = g.addr)
    (ix : (word v 12).setWidth 8 = BitVec.ofNat 8 i) (saved : SavedWords c m)
    (stack : ∀ r ∈ H.regions, ∀ j : Fin 7, NumDisjoint r.range (slot c j,8))
    (sp : word v 4 = c.rsp - 72) (ret : c.Returnable) (ctl : savedControls v = savedControls c.args) :
    ∃ o W s, ExecWithin image 260 (blk 49 Fn.__libc_malloc_impl.b49 v m []) o ∧ c.Returns o ∧
      s.owner = g.addr ∧ s.idx = i ∧ word o.values 0 = s.ptr ∧ o.values[22] = v[22] ∧
      KeptBytes m o.store W ∧ (∀ x ∈ W, SlotInterior g i x) ∧ HeapInv E o.store (H.addSlot s) ∧
      NewAlloc E o.store H (H.addSlot s) s.ptr n ∧ BytesKept m o.store H.allocs := by
  obtain ⟨u,first,str,ku⟩ := stride_run v [] inv hg greg
  obtain ⟨w,z,W,s,frame,kw,owner,si,ptr,kb,sites,after,alloc,bytes⟩ := enframe_run u [] i n inv hg layout idx avail
    freed fits vacant inj code str ((ku.word 13).trans index) ((ku.word 5).trans req) ((ku.word 15).trans greg) (by rw [ku.word 12,ix])
  obtain ⟨root,_,prov,reg,part⟩ := inv.1.groupRoot g hg
  have saves := saved.kept kb (fun j x hx => by
    have sub := interiorWithinRoot idx (sites x hx) part
    exact inj.apart (saved.rd j).1 (Nat.le_trans sub.2 (inv.1.regionsLow _ reg))
      (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (stack _ reg j).symm))
  have keep (j : Nat) (hj : j < Reg.count) (h : j = 4 ∨ j = 22 ∨ j = 39 ∨ j = 53) : w[j] = v[j] := by
    apply Eq.trans (kw j hj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ku j hj (by omega) (by omega) (by omega) (by omega)
  have wsp := (congrArg (Value.get 64) (keep 4 (by decide) (by decide))).trans sp
  have wc : savedControls w = savedControls c.args := by
    rw [←ctl]; unfold savedControls
    rw [keep 39 (by decide) (by decide),keep 53 (by decide) (by decide)]
  obtain ⟨o,done,returns,store,result,df⟩ := malloc_return c w z saves wsp ret wc
  exact ⟨o,W,s,(first.trans frame).exec done,returns,owner,si,result.trans ptr,df.trans (keep 22 (by decide) (by decide)),
    store ▸ kb,sites,store ▸ after,store ▸ alloc,store ▸ bytes⟩

end ProvableZdr.Mallocng.Malloc
