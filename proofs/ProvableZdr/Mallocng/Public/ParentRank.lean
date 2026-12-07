import ProvableZdr.Mallocng.Public.ParentIssuedGame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word StepsLe)
open AllocSlot hiding blk

/-- A change in the current task's phase preserves its identity and the domain of the task map in both directions. -/
theorem parent_source_task {c m H tid} (view : MemoryState c m H) (task : CallsTaskEntry m tid) : CallsTaskEntry c.call.mem tid := by
  have k := view.frame.kernel
  obtain ⟨t,task0,phase,current,_,eq⟩ := k.tasks
  have cur := k.current.symm.trans task.current
  have e : t=tid := Option.some.inj (current.symm.trans cur)
  refine ⟨cur,?_⟩
  intro t' val found
  by_cases same : t'=t
  · exact same.trans e
  · apply task.alone t' val
    change m.tasks.get? t'=some val
    rw [eq]
    change (c.call.mem.setTask t {task0 with phase}).task? t'=some val
    rw [task?_setTask];simpa only [ite_eq_right (Ne.symm same)] using found

noncomputable def parentLevelCost (k : Nat) : Nat :=
  4700+callsBudget image "__malloc_alloc_meta" amSiteSpec 0+parentIssuedCost k

noncomputable def parentLevelCostWithFrame (keepFrame : Bool) (rank : Nat) : Nat :=
  4700+callsBudget image "__malloc_alloc_meta" amSiteSpec 0+parentIssuedCostWithFrame keepFrame rank

theorem parent_fresh_level_with_frame (keepFrame : Bool) {rank} {x : ParentInvocation} (rec : SatisfiesCalls image "alloc_slot" (ScratchDepth.parentRunWithFrame keepFrame rank))
    (p : ParentInput x.c x.home x.d x.H x.sc x.n x.depth) (level : frameBound x.sc≤rank+1)
    (need : ParentNeedsMeta x.c.E x.d x.H x.sc) (s : Frames) {K : Knows} {L : Lifting image K} {tid : Tid}
    (task : CallsTaskEntry x.d.mem tid) {α : Type} {obs : KernelState → Decision → List α} (acc : List α) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (ScratchDepth.parentRunWithFrame keepFrame (rank+1)) x s tid obs acc) (parentLevelCostWithFrame keepFrame rank) acc
      (AllocSlot.blk 0 Fn.alloc_slot.b0 x.d.args x.d.mem s) := by
  obtain ⟨old,needs,enter⟩ := need
  obtain ⟨v,path,empty,state,inv,_,saved⟩ := enter s
  let m := freshMem x.d old
  let I := freshHeap x.H old
  have prior := parent_prologue p needs inv
  obtain ⟨u,call,entry⟩ := parent_meta_call p prior state saved s
  let z := metaCallMem v m
  let ctx := parentMetaContext x.c I u z
  have rootTask := parent_source_task p.memory task
  have after := parent_task entry.mem rootTask
  refine (parent_steps path (fun hi => hi "alloc_slot" _ 0 _ func_alloc_slot rfl)
    (parent_call_segment (steps:=12) (budget:=40+parentIssuedCostWithFrame keepFrame rank) AM.am_satisfies_sites func_alloc_slot
      (by change max 1 (((Fn.alloc_slot.ir place_alloc_slot).counts 131).length-0)≤12;decide)
      (fun hi => hi "alloc_slot" _ 131 _ func_alloc_slot rfl) call (d:=ctx) (Nat.zero_le _) entry.pre after ?_
      (fun _ _ bad => bad.elim))).mono (by unfold parentLevelCostWithFrame;omega)
  rintro o rs ⟨replies,J,am⟩
  have h := parent_meta_reply p prior entry empty am
  change ∀ r∈rs, SiteReply x.c.E z.current r at replies
  have cur : z.current=x.c.call.mem.current := entry.mem.frame.kernel.current
  rw [cur] at replies
  have pc := am.returns.1
  change o.tag=some ⟨64,memLoad (metaCallMem v m) (word u 4) 64⟩ at pc
  have rsp : word u 4=word v 4-8 := by rw [entry.sp,state.stack,p.sp,BitVec.ofNat_add];bv_omega
  have loc : word v 4-8=x.c.call.rsp-BitVec.ofNat 64 (entryOffset x.depth+96) := rsp ▸ entry.sp
  have cap : entryOffset x.depth+96≤stackScratch := by have := p.levels;unfold entryOffset stackScratch;omega
  have field := stack_within (i:=entryOffset x.depth+96) (n:=8) p.publicPre (by omega) cap
  have wr : Writable image.code m (word v 4-8) 8 := loc ▸ prior.caller.write.sub field.1 field.2
  rw [rsp,metaCallMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (wr.memStore _ _)] at pc
  refine ⟨_,ret_call_next image "alloc_slot" 132 _ s o _ (Fn.alloc_slot.b132 place_alloc_slot)
    (by rw [pc];rfl) func_alloc_slot rfl,?_⟩
  by_cases zero : word o.values 0=0
  · obtain ⟨out,run,result,frame⟩ := parent_meta_refused_at_depth p h zero
    exact (ScratchDepth.parent_terminal_with_frame (rank:=rank+1) rfl run (ScratchDepth.ParentReceipt.make result (fun _ => frame)) replies s acc).mono (by omega)
  · obtain ⟨w,m',go,issued⟩ := parent_meta_issued p h zero s
    have steps : StepsLe image 40 _ _ := StepsLe.blockAt func_alloc_slot go (by decide)
    exact parent_steps steps (fun hi => hi "alloc_slot" _ 132 _ func_alloc_slot rfl)
      (parent_issued_game_with_frame keepFrame rec p level issued s rootTask acc replies)

theorem parent_fresh_level {rank} {x : ParentInvocation} (rec : SatisfiesCalls image "alloc_slot" (parentRunSpec rank))
    (p : ParentInput x.c x.home x.d x.H x.sc x.n x.depth) (level : frameBound x.sc≤rank+1)
    (need : ParentNeedsMeta x.c.E x.d x.H x.sc) (s : Frames) {K : Knows} {L : Lifting image K} {tid : Tid}
    (task : CallsTaskEntry x.d.mem tid) {α : Type} {obs : KernelState → Decision → List α} (acc : List α) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (parentRunSpec (rank+1)) x s tid obs acc) (parentLevelCost rank) acc
      (AllocSlot.blk 0 Fn.alloc_slot.b0 x.d.args x.d.mem s) :=
  parent_fresh_level_with_frame false rec p level need s task acc

/-- All recursive parent activations run under their measured frame bound. -/
theorem parent_run_with_frame (keepFrame : Bool) (rank : Nat) : SatisfiesCalls image "alloc_slot" (ScratchDepth.parentRunWithFrame keepFrame rank) := by
  induction rank with
  | zero =>
    intro limit;refine ⟨0,?_⟩
    rintro x args m _ ⟨_,_,level,_⟩
    have pos : 0<frameBound x.sc := by unfold frameBound;split <;> (repeat' split) <;> decide
    omega
  | succ rank ih =>
    intro limit;refine ⟨parentLevelCostWithFrame keepFrame rank,?_⟩
    rintro x args m _ ⟨rfl,rfl,level,p⟩ s
    refine ⟨AllocSlot.blk 0 Fn.alloc_slot.b0 x.d.args x.d.mem s,by rw [Thread.enterFn_of_func func_alloc_slot];rfl,?_⟩
    intro K L tid cur alone α obs acc
    have large : 1<x.sc := by rcases p.choices with e|e|e <;> omega
    rcases parent_dispatch (c:=x.c) p.memory.inv p.memory.inj large (p.classOf.fits p.small).1 p.small p.classOf
      p.arg p.stack p.ret p.publicPre.code with need|⟨o,J,taken⟩
    · exact parent_fresh_level_with_frame keepFrame ih p level need s ⟨cur,alone⟩ acc
    · obtain ⟨result,frame⟩ := parent_reuse_output_at_depth p taken
      have game := ScratchDepth.parent_terminal_with_frame (keepFrame:=keepFrame) (x:=x) (rank:=rank+1) (zs:=[]) rfl taken.run (ScratchDepth.ParentReceipt.make result (fun _ => frame)) (by simp) s (L:=L) (tid:=tid) (obs:=obs) acc
      simpa only [callsObserved,List.flatMap_nil,List.append_nil] using game.mono (by unfold parentLevelCostWithFrame;omega : 4528≤parentLevelCostWithFrame keepFrame rank)

theorem parent_run (rank : Nat) : SatisfiesCalls image "alloc_slot" (parentRunSpec rank) :=
  parent_run_with_frame false rank

end ProvableZdr.Mallocng.Malloc.Public
