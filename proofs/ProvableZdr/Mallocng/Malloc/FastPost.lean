import ProvableZdr.Mallocng.ScratchDepth.MallocSpec
import ProvableZdr.Mallocng.Budget.Masks
import ProvableZdr.Mallocng.Malloc.FastRun
import ProvableZdr.Mallocng.Malloc.SpillFrame
import ProvableZdr.Mallocng.Malloc.UnlockReturn

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Range NumDisjoint KeptBytes savedControls ExecWithin)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)
open AllocSlot (saved spills remainingAvail setAvail SavedWords)

/-- Full public postcondition from the ordinary nonempty-mask edge. The
prologue is the only earlier writer on this path. -/
theorem fast_post_at_depth {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {Rule c g} (hp : HeapPre c c.call.args c.call.mem) (v : Regs) (hg : g∈c.H.metas)
    (layout : UserLayout g (word c.call.args 7).toNat) (fit : (word c.call.args 7).toNat+4≤g.stride)
    (mask : g.avail≠0) (ptr : word v 15=g.addr) (lock : word v 14=mallocLockAddr)
    (req : word v 5=word c.call.args 7) (sp : word v 4=c.call.rsp-72)
    (ctl : savedControls v=savedControls c.call.args) (df : v[22]=c.call.args[22]) :
    ∃ o, ExecWithin image 304 (blk 46 Fn.__libc_malloc_impl.b46 v (saved c.call) []) o ∧ (ScratchDepth.mallocSpecAt depth Rule).post c o [] := by
  let n := (word c.call.args 7).toNat
  let h := {g with avail := remainingAvail g}
  let J := c.H.updMetas (setAvail g.addr (remainingAvail g))
  let m := saved c.call
  let z := memStore m (g.addr+24) (remainingAvail g)
  have entry := save_kept c.call (spills c.call) c.call.mem
  have bit := KeptBytes.store m (g.addr+24) (remainingAvail g)
  have pre := entry.trans bit
  obtain ⟨u,first,inv,hm,idx,clear,free,vacant,ix,copy,ku⟩ := fast_run v [] (saved_inv hp) (hp.inj.of_space entry.space) hg mask hp.code ptr
  have geom : UserLayout h n := by
    cases layout with
    | regular a b c => exact .regular a b c
    | singleton a b c d => exact .singleton a b c d
    | dedicated a b c => exact .dedicated a b c
  have zone := availableWrite hp.inv.1 hg
  obtain ⟨mr,mhr,_,incl⟩ := zone.region
  have initial := SavedWords.prologue c.call (stack_words hp 6 (by decide))
  have foot := initial.kept bit (by
    intro j w hw; obtain rfl := List.mem_singleton.mp hw
    exact (hp.inj.of_space entry.space).apart (initial.rd j).1 (Nat.le_trans incl.2 (hp.inv.1.regionsLow mr mhr))
      (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ incl (savedRegions hp mr mhr j).symm))
  have top : word u 4=c.call.rsp-72 := (ku.word 4).trans sp
  have base : word u 4-8=c.call.rsp-80 := by rw [top]; bv_omega
  have sub : Within (word u 4-8,8) (scratchBase c,stackScratch) := by rw [base]; exact stack_within hp (by decide) (by decide)
  have rd := pre.readable (hp.stack.2.1.sub sub.1 sub.2)
  have wr := pre.writable (hp.stack.2.2.sub sub.1 sub.2)
  rw [hp.code] at wr
  have us (a : Range) (ha : a∈J.allocs) : NumDisjoint a (word u 4-8,8) := by
    obtain ⟨r,hr,_,lo,hi⟩ := hp.inv.1.allocsGroup a ha
    exact NumDisjoint.within ⟨lo,hi⟩ sub ((hp.scratchApart _ (by simp [scratch])).2.1 r hr)
  have uc : savedControls u=savedControls c.call.args := by rw [←ctl]; unfold savedControls; rw [ku,ku] <;> decide
  have req' : word u 5 = BitVec.ofNat 64 n := by rw [ku.word 5,req]; simp [n]
  have eight : (word u 12).setWidth 8 = BitVec.ofNat 8 g.avail.ctz.toNat := by
    rw [copy,ix,BitVec.setWidth_ofNat_of_le (by decide : 8≤64)]
  obtain ⟨o,W,s,run,returns,_,_,result,dir,kb,sites,after,alloc,_⟩ := unlock_return (g:=h) c.call u _ n inv hm geom idx clear free
    fit vacant (hp.inj.of_space pre.space) hp.code ((ku.word 14).trans lock) ix req' ((ku.word 15).trans ptr) eight foot
    (savedRegions hp) (Nat.le_trans (by decide : 80≤stackScratch) hp.stack.1) rd wr (scratch_fields hp inv.1 rfl sub) us top hp.ret uc
  have frame := pre.trans kb
  obtain ⟨root,_,prov,reg,part⟩ := hp.inv.1.groupRoot g hg
  have narrow := ScratchDepth.pre_at_depth hp upper
  have localW : ∀ w ∈ (ranges c.call (spills c.call) ++ [(g.addr+24,4)]) ++ ((word u 4-8,8)::W), LocalWrite c depth w := by
    intro w hw
    rcases List.mem_append.mp hw with old | rest
    · rcases List.mem_append.mp old with push | store
      · exact .inl (ScratchDepth.saved_sites_at_depth narrow (by omega) push)
      · obtain rfl := List.mem_singleton.mp store; exact .inr (.inr zone)
    · rcases List.mem_cons.mp rest with rfl | site
      · exact .inl (base ▸ stack_within (i := 80) (n := 8) narrow (by decide) lower)
      · have inside : SlotInterior g g.avail.ctz.toNat w := ⟨(sites w site).start,(sites w site).stop⟩
        exact .inr (.inr ⟨⟨_,reg,rfl,interiorWithinRoot (g:=g) idx inside part⟩,hp.inv.1.vacantRangeAllocs hg idx inside vacant⟩)
  have ud : u[22]=v[22] := by apply ku <;> decide
  obtain ⟨post,users⟩ := narrow.localPost returns (dir.trans (ud.trans df)) after rfl rfl (fun z => ⟨z,fun _ member => member⟩)
    (Budget.unchanged rfl (Budget.selected_vacancies hp.inv.1 hg mask)) frame localW
  exact ⟨o,first.exec run,⟨by constructor <;> simp,_,post,users,.inr (result ▸ alloc)⟩⟩

/-- The nonempty-mask return under the original public contract. -/
theorem fast_post {Rule c g} (hp : HeapPre c c.call.args c.call.mem) (v : Regs) (hg : g∈c.H.metas)
    (layout : UserLayout g (word c.call.args 7).toNat) (fit : (word c.call.args 7).toNat+4≤g.stride)
    (mask : g.avail≠0) (ptr : word v 15=g.addr) (lock : word v 14=mallocLockAddr)
    (req : word v 5=word c.call.args 7) (sp : word v 4=c.call.rsp-72)
    (ctl : savedControls v=savedControls c.call.args) (df : v[22]=c.call.args[22]) :
    ∃ o, ExecWithin image 304 (blk 46 Fn.__libc_malloc_impl.b46 v (saved c.call) []) o ∧ (mallocSpec Rule).post c o [] :=
  fast_post_at_depth (by decide) (Nat.le_refl _) hp v hg layout fit mask ptr lock req sp ctl df

end ProvableZdr.Mallocng.Malloc
