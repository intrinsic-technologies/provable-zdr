import ProvableZdr.Mallocng.Calloc.Area

namespace ProvableZdr.Mallocng.Calloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.StackWords

set_option maxRecDepth 8192

noncomputable abbrev zeroPC := place_calloc.pc Fn.calloc.code 35

noncomputable def zeroSpec : FnSpec KernelData :=
  {allzeropSpec with post := fun c o => allzeropSpec.post c o ∧ o.values[22]=c.call.args[22]}

theorem zero_within : ProvableZdr.Llama2c.SatisfiesWithin image "__malloc_allzerop" zeroSpec (fun _ => allzeropBound) := by
  intro c v m pre
  obtain ⟨t,o,entered,run,post⟩ := allzerop_within c v m pre
  obtain ⟨⟨rfl,rfl⟩,_⟩ := pre
  exact ⟨t,o,entered,run,post,Free.Direction.helper_df (by simp) entered run⟩

theorem push_view {c u o J} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) (post : HeapPost (inner c u) o J)
    (pc : BitVec 64) : HeapInv c.E (memStore o.store (calleeSP c.call) pc) J := by
  have kb := KeptBytes.store o.store (calleeSP c.call) pc
  have sub := slot_sub hp 4 (by decide)
  have sf := hp.scratchApart (scratchBase c callocScratch,callocScratch) (by simp [scratch])
  have retOff := (post.keepAfter _ (saved_mem c u 4)).1
  have refl (w : ProvableZdr.Llama2c.Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine ⟨post.inv.1,post.inv.2.1.frame post.inj kb ?_,post.inv.2.2.of_kept kb⟩
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  refine ⟨(child_writable hp post).1,?_⟩
  exact post.inv.1.layout.apart_fields (fun a ha => NumDisjoint.within (refl _) sub (sf.2.2 a ha))
    (NumDisjoint.within (refl _) sub sf.1.symm) (fun r hr => (retOff r hr).symm)

theorem replaced_step {E m J c p v} (inv : HeapInv E m J) (b : Back c p v) :
    ∃ u, (blk 4 Fn.calloc.b4 v m []).blockStep image = .next (blk 11 Fn.calloc.b11 u m []) ∧
      Back c p u ∧ word u 12=word v 12 := by
  have field := inv.2.1.fields ⟨mallocReplacedAddr,4,0⟩ (Ntf.static_mem_fields (List.mem_append_right _ (by simp [globalFields])))
  have rd : Readable m mallocReplacedAddr 4 := field.1
  have clear : memLoad m mallocReplacedAddr 32 = 0 := field.2
  have loc : place_calloc.pc Fn.calloc.code 15 + 6 + BitVec.signExtend 64 (place_calloc.rel32 Fn.calloc.code 1)=mallocReplacedAddr := by decide +kernel
  rw [Thread.blockStep_enter lookup,Fn.calloc.b4_eval,loc,ite_eq_left rd,clear]
  refine ⟨?_,?go,?_⟩
  case go => change Thread.transfer image _ _ _ (.jump _) = _; calloc_jump
  exact ⟨⟨b.ptr,b.sp,b.ctrl,b.df⟩,rfl⟩

theorem zero_call {c u o J p n v} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (post : HeapPost (inner c u) o J) (fresh : NewAlloc c.E o.store c.H J p n) (b : Back c.call p v) :
    ∃ w, StepsLe image 213 (blk 11 Fn.calloc.b11 v o.store []) (blk 12 Fn.calloc.b12 w (memStore o.store (calleeSP c.call) zeroPC) []) ∧
      Back c.call p w ∧ word w 12 = word v 12 := by
  let z := memStore o.store (calleeSP c.call) zeroPC
  have wr := child_writable hp post
  have loc := b.pushAddr
  have site : ∃ x, (blk 11 Fn.calloc.b11 v o.store []).blockStep image = .ofOption
      (Thread.enterFn image "__malloc_allzerop" x z [.call "calloc" 12 (some ⟨64,zeroPC⟩)]) ∧ word x 4=calleeSP c.call ∧
      word x 7=p ∧ CalleeSavedKept v x ∧ x[22]=v[22] := by
    unfold word at loc
    rw [Thread.blockStep_enter lookup,Fn.calloc.b11_eval]; dsimp only; rw [loc,ite_eq_left wr]
    exact ⟨_,rfl,rfl,b.ptr,CalleeSavedKept.refl _,rfl⟩
  obtain ⟨x,go,sp,ptr,keep,flag⟩ := site
  obtain ⟨s,hs,eq⟩ := allocated_slot (show (p,n) ∈ J.allocs from fresh.2.1 ▸ List.mem_cons_self)
  obtain ⟨g,_,_,view⟩ := (push_view hp post zeroPC).slotView hs
  let d : GetMetaCtx := ⟨⟨x,z⟩,J.ctx.secret,g,s.idx,s.offset,s.hdr⟩
  have ret : d.call.ret = zeroPC := by
    change memLoad z (word x 4) 64 = _; rw [sp]
    apply memLoad_memStore_kernel image.code _ _ (by decide) (by decide); exact wr
  have prep : zeroSpec.pre d x z := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,by rw [ret]; decide +kernel⟩,?_⟩
    · change Readable z (word x 4) 8; rw [sp]; exact ((post.keepAfter _ (saved_mem c u 4)).2).memStore _ zeroPC
    · change SlotView z _ g (word x 7) _ _ _; rw [ptr,← eq]; exact view
  obtain ⟨out,⟨⟨back,mem,_⟩,dir⟩,resume⟩ := StepsLe.call zero_within lookup go prep
  have tag : Frame.accepts (some ⟨64,zeroPC⟩) out.tag = true := by rw [back.1,ret]; rfl
  have run := resume _ tag (by rw [Thread.enter_of_func lookup]; rfl)
  change out.store=z at mem; rw [mem] at run
  have cs := keep.trans back.2.2
  refine ⟨out.values,run.mono (by change max 1 ((Fn.calloc.ir place_calloc).counts 11).length+(allzeropBound+1) ≤ 213; decide),
    ⟨cs.1.trans b.ptr,?_,(controls_saved cs).trans b.ctrl,?_⟩,cs.2.2.1⟩
  · rw [back.2.1]; change word x 4+8=c.call.rsp-24; rw [sp]; change c.call.rsp-32+8=c.call.rsp-24; bv_omega
  · change out.values[22]=x[22] at dir; rw [dir,flag]; exact b.df

end ProvableZdr.Mallocng.Calloc
