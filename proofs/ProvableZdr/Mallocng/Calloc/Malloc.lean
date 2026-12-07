import ProvableZdr.Mallocng.Calloc.PurePost

/-! The nested malloc call, its exact product, and the caller's saved words on its return. -/

namespace ProvableZdr.Mallocng.Calloc

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs Range KeptBytes NumDisjoint)
open ProvableZdr.Llama2c.StackWords

structure MallocSite (c : HeapCall) (u : Regs) : Prop where
  sp : word u 4 = calleeSP c.call
  size : (word u 7).toNat = count c.call
  r12 : word u 12 = word u 7
  ctrl : controls u = controls c.call.args
  df : u[22] = c.call.args[22]

noncomputable abbrev inner (c : HeapCall) (u : Regs) := child c u (pushed c.call mallocPC)

theorem malloc_site {c : HeapCall} {v} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (input : incoming v = first c.call) (fits : count c.call < 2^64) (stack : List (Frame KernelData)) :
    ∃ u, (blk 2 Fn.calloc.b2 v (prologue c.call) stack).blockStep image =
      .ofOption (Thread.enterFn image "malloc" u (pushed c.call mallocPC) (.call "calloc" 3 (some ⟨64,mallocPC⟩)::stack)) ∧
      MallocSite c u := by
  have top := congrArg (fun q => q.2.2.2.1) input
  have n := congrArg Prod.fst input
  have sz := congrArg (fun q => q.2.2.1) input
  have at_ : word v 4-8 = calleeSP c.call := by change word v 4 = c.call.rsp-24 at top; rw [top]; change _ = c.call.rsp-32; bv_omega
  have wr : Writable image.code (prologue c.call) (word v 4-8) 8 := at_ ▸
    (save_kept c.call (saveList c.call) c.call.mem).writable ((stack_room hp).write 4 (by decide))
  have call : ∃ u, (blk 2 Fn.calloc.b2 v (prologue c.call) stack).blockStep image =
      .ofOption (Thread.enterFn image "malloc" u (memStore (prologue c.call) (word v 4-8) mallocPC)
        (.call "calloc" 3 (some ⟨64,mallocPC⟩)::stack)) ∧ word u 4 = word v 4-8 ∧
      word u 7 = word v 12 * word v 7 ∧ word u 12 = word u 7 ∧ controls u = controls v ∧ u[22] = v[22] := by
    unfold word at wr; rw [Thread.blockStep_enter lookup,Fn.calloc.b2_eval,ite_eq_left wr]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,step,sp,p,r12,ctrl,df⟩ := call
  rw [at_] at step sp
  refine ⟨u,step,sp,?_,r12,ctrl.trans (congrArg (fun q => q.2.2.2.2.1) input),df.trans (congrArg (fun q => q.2.2.2.2.2) input)⟩
  change word v 12 = word c.call.args 6 at sz; change word v 7 = word c.call.args 7 at n
  rw [p,sz,n,BitVec.toNat_mul,Nat.mul_comm]; exact Nat.mod_eq_of_lt fits

theorem MallocSite.pre {c u Rule} (site : MallocSite c u) (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (rule : HeapRuleAt c.call.mem.current Rule) : (mallocSpec Rule).pre (inner c u) u (inner c u).call.mem := by
  obtain ⟨W,kb,_⟩ := entry_saves hp mallocPC
  obtain ⟨b,h⟩ := kb.eq
  have ctx := child_pre hp site.sp ((congrArg (fun q => q.2.2.2.1) site.ctrl).trans hp.fs) (site.df ▸ hp.df) site.size
    (by decide : mallocPC.toNat < Memory.userLimit)
  refine ⟨ctx,?_⟩
  change HeapRuleAt (pushed c.call mallocPC).current Rule
  rw [h]; exact rule

theorem saved_mem (c : HeapCall) (u : Regs) (i : SlotId) :
    (slot c.call i,8) ∈ (inner c u).keep := by
  apply List.mem_cons_of_mem; apply List.mem_append_left
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

theorem returned_footer {c u o J} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (post : HeapPost (inner c u) o J) : Footer c.call o.store := by
  intro i hi
  have member := saved_mem c u i
  have same : memLoad o.store (slot c.call i) 64 = memLoad (pushed c.call mallocPC) (slot c.call i) 64 := by
    apply memLoad_congr; intro j hj; exact post.keep _ member j hj
  exact ⟨(post.keepAfter _ member).2,same.trans (pushed_footer hp mallocPC i hi).2⟩

theorem child_writable {c u o J} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (post : HeapPost (inner c u) o J) : Writable image.code o.store (calleeSP c.call) 8 := by
  let d := inner c u
  let ch := fun x => ¬ OffHeap c.H J x
  have cm : CallMem d.call.mem o.store ch (ownWrites d) :=
    ⟨fun x h => post.frame.mappings x (Classical.byContradiction h),fun x lo h => post.frame.bytes x lo (Classical.byContradiction h),
      post.frame.files,post.frame.kernel⟩
  obtain ⟨W,kb,_⟩ := entry_saves hp mallocPC
  have sub := slot_sub hp 4 (by decide)
  apply AM.writable_through cm (kb.writable ((stack_room hp).write 4 (by decide)))
  · intro i hi; apply Classical.not_not.mpr
    intro r hr
    rcases List.mem_append.mp hr with old | new_
    · exact Free.off_of_apart (NumDisjoint.within (show Within r.range r.range from ⟨Nat.le_refl _,Nat.le_refl _⟩) sub
        ((hp.scratchApart _ (by simp [scratch])).2.1 r old)) ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
    · exact Free.off_of_apart ((post.keepAfter _ (saved_mem c u 4)).1 r new_).symm ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
  · intro b hb; apply Classical.not_not.mpr
    intro r hr; rcases List.mem_append.mp hr with old | new_
    · exact hp.inv.1.regionsCode r old b (hp.code ▸ hb)
    · exact post.inv.1.regionsCode r new_ b (hp.code ▸ hb)

end ProvableZdr.Mallocng.Calloc
