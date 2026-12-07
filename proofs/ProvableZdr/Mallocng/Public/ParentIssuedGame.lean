import ProvableZdr.Mallocng.ScratchDepth.ParentContract
import ProvableZdr.Mallocng.Public.ParentCalls

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint savedControls ExecWithin StepsLe)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

noncomputable def parentIssuedCost (rank : Nat) : Nat :=
  1500+callsBudget image "__mmap" mmapDFSpec 0+callsBudget image "alloc_slot" (parentRunSpec rank) 0

noncomputable def parentIssuedCostWithFrame (keepFrame : Bool) (rank : Nat) : Nat :=
  1500+callsBudget image "__mmap" mmapDFSpec 0+callsBudget image "alloc_slot" (ScratchDepth.parentRunWithFrame keepFrame rank) 0

/-- Each block-133 branch returns through a real callee. Only the nested branch uses the induction hypothesis. -/
theorem parent_issued_game_with_frame (keepFrame : Bool) {rank I v m rs} {x : ParentInvocation} (childGame : SatisfiesCalls image "alloc_slot" (ScratchDepth.parentRunWithFrame keepFrame rank))
    (p : ParentInput x.c x.home x.d x.H x.sc x.n x.depth) (level : frameBound x.sc≤rank+1)
    (h : ParentIssued x.c x.home x.d x.H I x.sc x.n x.depth v m) (s : Frames)
    {K : Knows} {L : Lifting image K} {tid : Tid} (rootTask : CallsTaskEntry x.c.call.mem tid)
    {α : Type} {obs : KernelState → Decision → List α} (acc : List α) (trace : ∀ r∈rs, SiteReply x.c.E x.c.call.mem.current r) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (ScratchDepth.parentRunWithFrame keepFrame (rank+1)) x s tid obs acc) (parentIssuedCostWithFrame keepFrame rank)
      (acc++callsObserved obs rs) (AllocSlot.blk 133 Fn.alloc_slot.b133 v m s) := by
  have loc133 : ExpiryLocalImage image → ExpiryLocal image.code (Fn.alloc_slot.b133 place_alloc_slot) :=
    fun hi => hi "alloc_slot" _ 133 _ func_alloc_slot rfl
  by_cases half : 16*unitsAt m x.sc+16≤2048
  · obtain ⟨w,steps,b⟩ := parent_nested_branch p h half s
    have site := (show word w 4=word v 4 from congrArg (Value.get 64) (b.kept 4 (by decide) (by decide))) ▸ h.site
    have count := (site.access (show (word w 4+24,8)∈recursiveWrites w by simp [recursiveWrites])).2
    have cls := (site.access (show (word w 4+16,4)∈recursiveWrites w by simp [recursiveWrites])).2
    have push := (site.access (show (word w 4-8,8)∈recursiveWrites w by simp [recursiveWrites])).2
    obtain ⟨u,call,sp,equal⟩ := b101_call w m s count cls push
    have regs : RecursiveCallRegs w u := ⟨sp,equal⟩
    have entry := parent_child_entry p h half b regs
    let y : ParentInvocation := ⟨x.c,x.home,⟨u,nestedCallMem w m⟩,I,parentClass (unitsAt m x.sc),16*unitsAt m x.sc+12,x.depth+1⟩
    have pre : (ScratchDepth.parentRunWithFrame keepFrame rank).pre y u (nestedCallMem w m) := ⟨rfl,rfl,by change frameBound (parentClass (unitsAt m x.sc))≤rank;have := b.rank;omega,entry.input⟩
    have small : (ScratchDepth.parentRunWithFrame keepFrame rank).size y≤0 := Nat.zero_le _
    refine (parent_steps steps loc133 (parent_call_segment (spec:=ScratchDepth.parentRunWithFrame keepFrame rank) (steps:=12) (budget:=550) childGame
      func_alloc_slot (by change max 1 (((Fn.alloc_slot.ir place_alloc_slot).counts 101).length-0)≤12;decide)
      (fun hi => hi "alloc_slot" _ 101 _ func_alloc_slot rfl) call small pre (parent_task entry.input.memory rootTask) ?_
      (fun _ _ impossible => impossible.elim))).mono (by unfold parentIssuedCostWithFrame;omega)
    rintro o zs ⟨replies,J,receipt⟩
    have out := receipt.outcome
    obtain ⟨result,P,run,after,frame⟩ := parent_child_result_at_depth p h half b regs entry out
    have tag := out.returns.1
    change o.tag=some ⟨64,memLoad (nestedCallMem w m) (word u 4) 64⟩ at tag
    rw [sp,(recursiveCall_words w m h.mem.inj site.window count cls push).2.2] at tag
    have all (r) (hr : r∈rs++zs) := (List.mem_append.mp hr).elim (trace r) (replies r)
    exact ⟨_,ret_call_next image "alloc_slot" 102 _ s o _ (Fn.alloc_slot.b102 place_alloc_slot)
      (by rw [tag];rfl) func_alloc_slot rfl,by
        simpa only [callsObserved,List.flatMap_append,List.append_assoc] using ScratchDepth.parent_terminal_with_frame (rank:=rank+1) (x:=x)
          rfl run (ScratchDepth.ParentReceipt.make after (fun e => frame (receipt.frame e))) all s (L:=L) (obs:=obs) (tid:=tid) acc⟩
  · have large := Nat.lt_of_not_ge half
    have field : Within (word v 4+16,8) (recursiveWindow (word v 4)) := by
      apply Within.trans _ h.site.inside
      have a := h.site.window.words;constructor <;> dsimp only <;> omega
    have reqAddr : word v 4+16=x.d.rsp-72 := by rw [h.sp];bv_omega
    obtain ⟨w,z,planned,steps,regs,req,state,counts,plan⟩ := mapped_group_to_call v s x.sc x.n
      h.mem.inv h.mem.inj p.publicPre.code (p.classOf.fits p.small).1 p.small h.ctx h.class12 h.class14 h.stride
      (h.site.rd.sub field.1 field.2) (reqAddr ▸ h.req) large
    obtain ⟨u,call,enter,entry⟩ := parent_map_call p h state regs s
    let callee : Call := ⟨u,mmapCallMem w z⟩
    have pre : mmapDFSpec.pre callee u callee.mem := entry.pre
    refine (parent_steps steps loc133 (parent_call_segment (steps:=12) (budget:=132) mmap_df_satisfies
      func_alloc_slot (by change max 1 (((Fn.alloc_slot.ir place_alloc_slot).counts 65).length-0)≤12;decide)
      (fun hi => hi "alloc_slot" _ 65 _ func_alloc_slot rfl) call (d:=callee) (Nat.zero_le _) pre
      (parent_task entry.mem rootTask) ?_ (fun _ _ impossible => impossible.elim))).mono (by unfold parentIssuedCostWithFrame;omega)
    rintro o zs ⟨post,dir⟩
    have direction := dir.trans (enter.kept 22 (by decide) (by decide))
    obtain ⟨result,P,run,after,frame⟩ := parent_map_result_at_depth p h large regs counts plan enter entry post direction
    have ret : callee.Returns o := by rcases post with ⟨_,_,_,_,_,_,_,_,_,_,r,_⟩|⟨_,_,r,_⟩ <;> exact r
    have tag := ret.1
    change o.tag=some ⟨64,memLoad (mmapCallMem w z) (word u 4) 64⟩ at tag
    have sp : word w 4=word v 4 := congrArg (Value.get 64) (List.cons.inj regs).1
    have push := (h.site.access (show (word v 4-8,8)∈recursiveWrites v by simp [recursiveWrites])).2
    have atW : Writable image.code z (word w 4-8) 8 := sp ▸ state.kept.writable push
    rw [enter.rsp,mmapCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (atW.memStore _ _)] at tag
    have site : HeapMmapSite u := ⟨Or.inr (enter.args ▸ rfl),Or.inl (enter.args ▸ rfl),enter.args ▸ rfl,enter.args ▸ rfl⟩
    have replies := site.siteReplies (E := x.c.E) (c:=callee) (mmapFloor_of_private (by rw [enter.args])) post
    change ∀ r∈zs, SiteReply x.c.E (mmapCallMem w z).current r at replies
    rw [entry.mem.frame.kernel.current] at replies
    have all (r) (hr : r∈rs++zs) := (List.mem_append.mp hr).elim (trace r) (replies r)
    exact ⟨_,ret_call_next image "alloc_slot" 66 _ s o _ (Fn.alloc_slot.b66 place_alloc_slot)
      (by rw [tag];rfl) func_alloc_slot rfl,by
        simpa only [callsObserved,List.flatMap_append,List.append_assoc] using ScratchDepth.parent_terminal_with_frame (rank:=rank+1) (x:=x)
          rfl run (ScratchDepth.ParentReceipt.make after (fun _ => frame)) all s (L:=L) (obs:=obs) (tid:=tid) acc⟩

theorem parent_issued_game {rank I v m rs} {x : ParentInvocation} (childGame : SatisfiesCalls image "alloc_slot" (parentRunSpec rank))
    (p : ParentInput x.c x.home x.d x.H x.sc x.n x.depth) (level : frameBound x.sc≤rank+1)
    (h : ParentIssued x.c x.home x.d x.H I x.sc x.n x.depth v m) (s : Frames)
    {K : Knows} {L : Lifting image K} {tid : Tid} (rootTask : CallsTaskEntry x.c.call.mem tid)
    {α : Type} {obs : KernelState → Decision → List α} (acc : List α) (trace : ∀ r∈rs, SiteReply x.c.E x.c.call.mem.current r) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (parentRunSpec (rank+1)) x s tid obs acc) (parentIssuedCost rank)
      (acc++callsObserved obs rs) (AllocSlot.blk 133 Fn.alloc_slot.b133 v m s) :=
  parent_issued_game_with_frame false childGame p level h s rootTask acc trace

end ProvableZdr.Mallocng.Malloc.Public
