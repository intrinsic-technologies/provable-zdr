import ProvableZdr.Mallocng.Free.Nested
import ProvableZdr.Mallocng.Free.Dispatch

/-! Call nontrivial_free and recover its concrete memory, registers and abstract release outcome. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe Range KeptBytes AllInjective)

noncomputable abbrev releasePC := place___libc_free.pc Fn.__libc_free.code 105
def calleeWrites (c : Call) (g : Meta) (H : HeapState) : List Range :=
  [(childSP c,8)] ++ (childStack c g :: H.footprint)

theorem slow_prepare {c : HeapCall} {g s n} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (code : c.E.code = image.code) (member : g ∈ c.H.metas) (slot : s ∈ c.H.slots)
    (owner : s.owner = g.addr) (geom : SlotGeom g s) (live : s.occ = .user n)
    (ptr : word c.call.args 7 = s.ptr) (nz : s.ptr ≠ 0) (exclusive : HeaderExclusive c.H s.ptr)
    (slow : ¬ fastCase g s.idx) :
    let mid := headerMem c.call s.ptr
    ∃ w, StepsLe image 225 (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem [])
        (blk 29 Fn.__libc_free.b29 w mid []) ∧ HeapInv c.E mid (dropUser c.H s.ptr) ∧
      MaskFrame w = readyFrame c.call g s := by
  dsimp only
  obtain ⟨v, start, inv, fv, mask, freed, self, all⟩ :=
    prepare pre code member slot owner geom live ptr nz exclusive
  have transit := dropUser_transit pre.inv.1 slot rfl (show s.occ.isUser = true by rw [live]; rfl)
  rw [owner] at transit
  have kb := (push_footprint c.call.args c.call.mem).trans (header_footprint _ s.ptr)
  obtain ⟨_,w,path,frame⟩ := (mask_dispatch v _ inv member geom (pre.inj.of_space kb.space) code transit
    (congrArg Prod.fst fv) mask freed self all).resolve_left (fun h => slow h.1)
  exact ⟨w,start.trans path,inv,frame.trans fv⟩

theorem release_call {c : HeapCall} {m H W g s} (v : Regs)
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (code : c.E.code = image.code)
    (inv : HeapInv c.E m H) (kb : KeptBytes c.call.mem m W) (regions : H.regions = c.H.regions)
    (member : g ∈ H.metas) (geom : SlotGeom g s) (transit : ∀ x ∈ H.slots, x.owner = g.addr → x.idx ≠ s.idx)
    (frame : MaskFrame v = readyFrame c.call g s) :
    ∃ w m' H' mi, StepsLe image (20 + Ntf.ntfBound (64-g.sc)) (blk 29 Fn.__libc_free.b29 v m [])
        (blk 31 Fn.__libc_free.b31 w m' []) ∧
      NtfRel H g s.idx H' mi ∧ HeapInv c.E m' H' ∧ KeptBytes m m' (calleeWrites c.call g H) ∧
      word w 0 = mi.1 ∧ word w 2 = mi.2 ∧ word w 4 = c.call.rsp - 40 ∧
      word w 12 = mallocLockAddr ∧ ReturnRegs w = ReturnRegs c.call.args := by
  have locks := needLocks_zero inv
  obtain ⟨a, step, lock, three, five, four, fa⟩ := b29_unlocked v m [] locks.1 locks.2
  have sp : word a 4 = c.call.rsp - 40 := (congrArg (Value.get 64) four).trans (congrArg (fun q => q.2.1) frame)
  have pushAt : word a 4 - 8 = childSP c.call := by rw [sp,childSP]; bv_omega
  have sub := stack_within pre (k := 48) (n := 8) (by decide) (by decide)
  have wr : Writable image.code m (word a 4 - 8) 8 := by
    rw [pushAt,← code]; exact kb.writable (pre.stack.2.2.sub sub.1 sub.2)
  obtain ⟨u, call, addr, index, lock', usp, fu⟩ := b30_call a m [] wr
  rw [pushAt] at call usp
  have push := KeptBytes.store m (childSP c.call) releasePC
  have after := child_push_inv pre inv (pre.inj.of_space kb.space) regions releasePC
  let d : NtfCtx := ⟨⟨u,memStore m (childSP c.call) releasePC⟩,c.E,H,g,s.idx⟩
  have idx : word a 5 = BitVec.ofNat 64 s.idx := (congrArg (Value.get 64) five).trans (congrArg (fun q => q.2.2.1) frame)
  have ret : d.call.ret = releasePC := by
    change memLoad _ (word u 4) 64 = _; rw [usp]; exact child_push_return pre kb releasePC
  have hp : ntfDF.pre d u d.call.mem := ntf_ready u pre code regions after (kb.trans push) member usp
    (addr.trans ((congrArg (Value.get 64) three).trans (congrArg Prod.fst frame)))
    (by rw [index,idx]; simp) geom.idxLe geom.availClear geom.freedClear transit
    (by rw [child_push_return pre kb]; decide +kernel)
  obtain ⟨o,⟨⟨back,H',mi,rel,hmem,val,len,writes⟩,df⟩,resume⟩ := StepsLe.call ntfDF_within func_free call hp
  have accept : Frame.accepts (some ⟨64,releasePC⟩) o.tag = true := by rw [back.1,ret]; rfl
  have path := resume _ accept (by rw [Thread.enter_of_func func_free]; rfl)
  have ss : d.stack = childStack c.call g := by unfold NtfCtx.stack; change (word u 4 - _,_) = _; rw [usp]; rfl
  have footprint : KeptBytes d.call.mem o.store (d.stack :: H.footprint) := writes
  rw [ss] at footprint
  have k := push.trans footprint
  have h := ntf_charges rel
  have inv' : HeapInv c.E o.store H' := ⟨rel.wf inv.1 member geom.idxLe geom.availClear geom.freedClear transit,
    hmem,(inv.2.2.of_kept k).congr rel.keeps.regions h.2 (congrArg Ctx.brk rel.keeps.ctx) h.1⟩
  refine ⟨o.values,o.store,H',mi,((StepsLe.blockAt func_free step (n := 4) (by decide)).trans path).mono ?_,
    rel, inv', k, val,len,?_,?_,?_⟩
  · change 4 + (max 1 ((Fn.__libc_free.ir place___libc_free).counts 30).length + (Ntf.ntfBound (64-g.sc)+1)) ≤ _
    have count : max 1 ((Fn.__libc_free.ir place___libc_free).counts 30).length ≤ 8 := by decide
    omega
  · rw [back.2.1]; change word u 4 + 8 = _; rw [usp,childSP]; bv_omega
  · exact back.2.2.2.2.1.trans ((congrArg (Value.get 64) lock').trans lock)
  · exact (returnRegs_of_saved back.2.2 df).trans (fu.trans (fa.trans (congrArg (fun q => q.2.2.2.2) frame)))

end ProvableZdr.Mallocng.Free
