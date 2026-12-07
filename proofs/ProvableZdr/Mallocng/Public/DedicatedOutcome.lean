import ProvableZdr.Mallocng.Public.DedicatedMeta
import ProvableZdr.Mallocng.Public.MetaCallerReturn

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word savedControls StepsLe)
open AllocSlot (GroupPlacement)

structure PendingReturn (c : HeapCall) (v : Regs) (m : KernelData) (J : HeapState) : Prop where
  caller : CallerMemory c m J
  rsp : word v 4=c.call.rsp-72
  control : savedControls v=savedControls c.call.args
  df : v[22].get 1=0
  req : word v 5=word c.call.args 7
  len : word v 12=word c.call.args 7+20
  lock : word v 14=mallocLockAddr
  bounded : request c≤requestMax
  large : mmapThreshold ≤ request c
  pages : J.dataPages ≤ c.H.dataPages + Budget.need (request c)
  init : J.ctx.initDone=1
  member : pendingRegion c (word v 3)∈J.regions
  placement : GroupPlacement c.call.mem (word v 3) (dedicatedPages c)
  frame : HeapFrameW c.H (ownWrites c ScratchDepth.dedicatedDepth) c.call.mem m J

theorem dedicated_meta_return {c d args m o zs J}
    (hp : HeapPre c c.call.args c.call.mem) (ctx : pendingMetaContext c d args m)
    (post : metaCallerSpec.post d o zs) (am : AmPost d o J) (frame : MetaCallerFrame d o J) :
    PendingReturn c o.values o.store J := by
  obtain ⟨⟨⟨dc,env,tp,keep,_⟩,pending⟩,v,z,state,entry,rfl,caller⟩ := ctx
  have hargs : d.call.args=args := congrArg (fun x : Call => x.args) dc
  have hmem : d.call.mem=dedicatedMetaMem v z := congrArg Call.mem dc
  have top : d.call.rsp=c.call.rsp-80 := by
    change word d.call.args 4=_; rw [hargs,entry.sp,state.regs.sp,BitVec.sub_sub];rfl
  have reg : pendingRegion c (word args 3)∈d.H.regions := by rw [pending]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have member := am.rel.groupsIn _ reg ⟨0,rfl⟩
  have moved := (caller_meta_return 80 (by decide) (by decide) hp env tp keep top
    (hmem ▸ caller) am frame).1
  have paid := am.dataPages
  rw [pending,AllocSlot.groupRegion_charge] at paid
  have charge := Budget.directNeed (H:=c.H) (J:=J) state.large (Nat.le_refl 2)
    (Nat.le_refl (dedicatedPages c)) (by rw [Nat.add_right_comm]; exact paid)
  obtain ⟨_,rsp,bx,bp,len,_,lock,_,ctl⟩ := am.returns
  refine ⟨moved,by rw [rsp,top];bv_omega,
    ctl.trans (hargs ▸ entry.ctl.trans state.regs.ctl),post.2.1,
    bp.trans (hargs ▸ entry.bp.trans state.regs.req),len.trans (hargs ▸ entry.len.trans state.len),
    lock.trans (hargs ▸ entry.lock.trans state.lock),state.bounded,state.large,charge,am.rel.init,?_,?_,?_⟩
  · rw [bx,hargs];exact member
  · rw [bx,hargs,entry.group];exact state.placement
  · apply ScratchDepth.meta_return_frame (offset := 80) _ am tp top
      (Nat.le_trans (by decide : ScratchDepth.dedicatedDepth ≤ stackScratch) hp.stack.1) (by decide)
    rw [hmem,pending,entry.group]
    exact dedicated_meta_push_at_depth hp state

/-- The null test at block 29 copies the returned metadata address into R15 before branching. -/
theorem b29_result (v : Regs) (m : KernelData) (s : Frames) :
    ∃ w, (blk 29 Fn.__libc_malloc_impl.b29 v m s).blockStep image = .next
      (if word v 0=0 then blk 37 Fn.__libc_malloc_impl.b37 w m s else blk 30 Fn.__libc_malloc_impl.b30 w m s) ∧
      word w 0=word v 0 ∧ word w 15=word v 0 ∧ seqKept v w := by
  have out := Fn.__libc_malloc_impl.b29_eval image.code m place___libc_malloc_impl v
  simp only [Refine.testFlags_ZF,BitVec.and_self,beq_iff_eq] at out
  by_cases zero : word v 0=0
  · simp only [ite_eq_left zero]
    change Value.get 64 v[0]=0 at zero
    rw [ite_eq_left zero] at out
    rw [Thread.blockStep_enter func_malloc,out]
    refine ⟨?_,?jump,?_,?_,?_⟩
    case jump => malloc_jump
    all_goals rfl
  · simp only [ite_eq_right zero]
    change Value.get 64 v[0]≠0 at zero
    rw [ite_eq_right zero] at out
    rw [Thread.blockStep_enter func_malloc,out]
    refine ⟨?_,?jump,?_,?_,?_⟩
    case jump => malloc_jump
    all_goals rfl

theorem PendingReturn.kept {c v w m J} (p : PendingReturn c v m J) (k : seqKept v w) : PendingReturn c w m J := by
  simp only [seqKept,seqValues,List.cons.injEq,and_true] at k
  obtain ⟨bx,sp,bp,len,lock,df,mx,fs⟩ := k
  have group : word w 3=word v 3 := congrArg (Value.get 64) bx
  refine ⟨p.caller,(congrArg (Value.get 64) sp).trans p.rsp,?_,df ▸ p.df,
    (congrArg (Value.get 64) bp).trans p.req,(congrArg (Value.get 64) len).trans p.len,
    (congrArg (Value.get 64) lock).trans p.lock,p.bounded,p.large,p.pages,p.init,group ▸ p.member,group ▸ p.placement,p.frame⟩
  exact (show savedControls w=savedControls v by simp only [savedControls,word,mx,fs]).trans p.control

end ProvableZdr.Mallocng.Malloc.Public
